import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
The two half-interval capacities follow from the verified search on 45 sites. Cached progression implications and exact suffix capacities reduce the bound to ordinary kernel decisions.
-/

namespace OMA.Erdos142Physical

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

/-- Counting chosen positions over adjacent half-open intervals adds their counts. -/
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

def backwards (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem backwards_free {s : Nat → Bool} (free : Free s 90) : Free (backwards s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [backwards,e2] using p2)
    (by simpa only [backwards,e1] using p1)
    (by simpa only [backwards,e0] using p0)

theorem backwards_count (s : Nat → Bool) (i n : Nat) (within : i+n≤90) :
    count (backwards s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

end FourTermInterval

namespace FourAP90

/-- A canonical progression-free set cannot contain all terms of a positive-step progression.
The finite-image proof is the forward direction of mucoucah's canonical R40 apFree_iff. -/
theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

end FourAP90

namespace FourAP90

/-- The Boolean function at index i records whether i+1 belongs to the set. -/
def selected (T : Finset ℕ) (i : ℕ) : Bool := decide (i+1 ∈ T)

theorem selected_free {T : Finset ℕ} (h : (T : Set ℕ).IsAPOfLengthFree 4) (n : ℕ) :
    FourTermInterval.Free (selected T) n := by
  intro a d hd _ h0 h1 h2 h3
  simp only [selected, decide_eq_true_eq] at h0 h1 h2 h3
  apply no_terms (S := T) (k := 4) (a := a+1) h (by decide) hd
  intro t ht
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · simpa using h0
  · have e : a+1+1*d = a+d+1 := by omega
    rwa [e]
  · have e : a+1+2*d = a+2*d+1 := by omega
    rwa [e]
  · have e : a+1+3*d = a+3*d+1 := by omega
    rwa [e]

theorem window_count (T : Finset ℕ) (i n : ℕ) :
    FourTermInterval.count (selected T) i n =
      (T.filter fun x => i < x ∧ x ≤ i+n).card := by
  induction n generalizing i with
  | zero =>
    rw [FourTermInterval.count]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    omega
  | succ n ih =>
    let R := T.filter fun x => i+1 < x ∧ x ≤ (i+1)+n
    have nextcount : FourTermInterval.count (selected T) (i+1) n = R.card := ih (i+1)
    have fresh : i+1 ∉ R := by simp [R]
    rw [FourTermInterval.count, nextcount]
    by_cases member : i+1 ∈ T
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = insert (i+1) R := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          by_cases eq : x = i+1
          · exact Or.inl eq
          · exact Or.inr ⟨hx, by omega, by omega⟩
        · rintro (rfl | ⟨hx, hlo, hhi⟩)
          · exact ⟨member, by omega, by omega⟩
          · exact ⟨hx, by omega, by omega⟩
      rw [decomp, Finset.card_insert_of_notMem fresh]
      simp [selected, member, Nat.add_comm]
    · have decomp : (T.filter fun x => i < x ∧ x ≤ i+(n+1)) = R := by
        ext x
        simp only [Finset.mem_filter, R]
        constructor
        · rintro ⟨hx, hlo, hhi⟩
          have ne : x ≠ i+1 := fun e => member (e ▸ hx)
          exact ⟨hx, by omega, by omega⟩
        · rintro ⟨hx, hlo, hhi⟩
          exact ⟨hx, by omega, by omega⟩
      rw [decomp]
      simp [selected, member]


theorem half_counts {T : Finset ℕ} (inside : T ⊆ Finset.Icc 1 90) :
    FourTermInterval.count (selected T) 0 45 = (T.filter (fun i => i ≤ 45)).card ∧
    FourTermInterval.count (selected T) 45 45 = (T.filter (fun i => ¬ i ≤ 45)).card := by
  constructor <;> rw [window_count] <;> apply congrArg Finset.card <;> ext j
  all_goals
    simp only [Finset.mem_filter]
    constructor <;> intro h
    · exact ⟨h.1, by omega⟩
    · have bounds := Finset.mem_Icc.mp (inside h.1)
      exact ⟨h.1, by omega, by omega⟩
end FourAP90
end OMA.Erdos142Physical

namespace OMA.Erdos142Physical

namespace FourTermInterval


/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose


theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

/-- Search every subset which could still reach the requested size. -/
def search : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1, i, prior, need+1 =>
    decide (need ≤ left) &&
      ((allowed prior i && search left (i+1) (i::prior) need) ||
       search left (i+1) prior (need+1))

theorem search_complete {chosen : Nat → Bool} {n : Nat} (free : Free chosen n)
    (left i : Nat) (prior : List Nat) (need : Nat) (hi : i+left ≤ n)
    (hp : ∀ y ∈ prior, chosen y = true) (hn : need ≤ count chosen i left) :
    search left i prior need = true := by
  induction left generalizing i prior need with
  | zero =>
    have h : need = 0 := by simpa [count] using hn
    simp [h, search]
  | succ left ih =>
    cases need with
    | zero => simp [search]
    | succ k =>
      have bound := count_le chosen i (left+1)
      have enough : k ≤ left := by omega
      simp only [search, enough, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      cases hc : chosen i with
      | false =>
        right
        apply ih (i+1) prior (k+1) (by omega) hp
        simpa [count, hc] using hn
      | true =>
        left
        refine ⟨allowed_of_free free (by omega) hc hp, ?_⟩
        apply ih (i+1) (i::prior) k (by omega)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hc
          · exact hp y hmem
        · simp only [count, hc, if_true] at hn
          omega

theorem upper_of_search {n k : Nat} (checked : search n 0 [] (k+1) = false)
    {chosen : Nat → Bool} (free : Free chosen n) : count chosen 0 n ≤ k := by
  by_cases h : count chosen 0 n ≤ k
  · exact h
  exfalso
  have impossible := search_complete free n 0 [] (k+1) (by omega) (by simp) (by omega)
  simp [checked] at impossible

theorem upper12 {chosen : Nat → Bool} (h : Free chosen 12) : count chosen 0 12 ≤ 8 :=
  upper_of_search (by decide +kernel) h


end FourTermInterval

namespace FourTermInterval

/-- A shorter translated interval inherits progression-freeness from the full interval. -/
theorem free_translate {chosen : Nat → Bool} {n start width : Nat}
    (h : Free chosen n) (inside : start+width ≤ n) :
    Free (fun j => chosen (start+j)) width := by
  intro a d hd hend h0 h1 h2 h3
  apply h (start+a) d hd (by omega) h0
  · simpa only [Nat.add_assoc] using h1
  · simpa only [Nat.add_assoc] using h2
  · simpa only [Nat.add_assoc] using h3

theorem count_translate (chosen : Nat → Bool) (start i width : Nat) :
    count (fun j => chosen (start+j)) i width = count chosen (start+i) width := by
  induction width generalizing i with
  | zero => rfl
  | succ width ih =>
    simp only [count, ih, Nat.add_assoc]

/-- Counts of a partial selection give rigorous lower bounds on counts of every completion. -/
theorem count_monotone {p q : Nat → Bool} (sub : ∀ j, p j = true → q j = true)
    (i width : Nat) : count p i width ≤ count q i width := by
  induction width generalizing i with
  | zero => exact Nat.le_refl 0
  | succ width ih =>
    have prev := ih (i+1)
    cases h : p i with
    | true =>
      have hq := sub i h
      simpa only [count, h, hq, if_true, Nat.add_le_add_iff_left] using prev
    | false =>
      cases hq : q i <;> simp [count, h, hq] <;> omega

/-- A branch may discard a partial selection violating a verified smaller interval bound.
This also applies when deletion does not give a useful bound for the full interval. -/
theorem partial_window_bound {chosen : Nat → Bool} {n start width b : Nat}
    (h : Free chosen n) (inside : start+width ≤ n)
    (bound : ∀ s : Nat → Bool, Free s width → count s 0 width ≤ b)
    (prior : List Nat) (hp : ∀ j ∈ prior, chosen j = true) :
    count (fun j => prior.contains j) start width ≤ b := by
  have translated := bound (fun j => chosen (start+j)) (free_translate h inside)
  rw [count_translate, Nat.add_zero] at translated
  exact Nat.le_trans (count_monotone (fun j hj => hp j (List.contains_iff_mem.mp hj)) start width) translated


end FourTermInterval

namespace FourTermInterval.Capped

/-- A suffix cap may depend on the remaining width; every cap supplied to the
soundness theorem has its own proof on actual progression-free selections. -/
def search (cap : Nat → Nat) : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1,i,prior,need+1 =>
    decide (need+1 ≤ cap (left+1)) &&
    (search cap left (i+1) prior (need+1) ||
     (allowed prior i && search cap left (i+1) (i::prior) need))

theorem complete {cap : Nat → Nat} {s : Nat → Bool} {n : Nat} (free : Free s n)
    (bounded : ∀ j r, j+r ≤ n → count s j r ≤ cap r)
    (r i : Nat) (prior : List Nat) (need : Nat) (within : i+r ≤ n)
    (past : ∀ x ∈ prior, s x = true) (enough : need ≤ count s i r) :
    search cap r i prior need = true := by
  induction r generalizing i prior need with
  | zero =>
    have noNeed : need=0 := by simpa only [count] using Nat.eq_zero_of_le_zero enough
    simp only [noNeed,search]
  | succ r ih =>
    cases need with
    | zero => rfl
    | succ need =>
      have c : need+1 ≤ cap (r+1) := Nat.le_trans enough (bounded i (r+1) within)
      simp only [search,c,decide_true,Bool.true_and,Bool.or_eq_true_iff,Bool.and_eq_true_iff]
      cases chosen : s i with
      | false =>
        left
        exact ih (i+1) prior (need+1) (by omega) past (by simpa [count,chosen] using enough)
      | true =>
        right
        refine ⟨allowed_of_free free (by omega) chosen past,?_⟩
        apply ih (i+1) (i::prior) need (by omega)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact chosen
          · exact past x h
        · simp only [count,chosen,if_true] at enough
          omega

def CapsValid (values : List Nat) : Prop :=
  ∀ n, n < values.length → ∀ s : Nat → Bool, Free s n → count s 0 n ≤ values[n]!

theorem first : CapsValid [0] := by
  intro n range s _
  have eq : n=0 := by simpa using range
  subst n
  simp [count]

theorem extend {cs : List Nat} {b : Nat} (old : CapsValid cs)
    (new : ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length ≤ b) :
    CapsValid (cs++[b]) := by
  intro n hn s free
  by_cases before : n<cs.length
  · simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left before] using old n before s free
  · have last : n=cs.length := by simp only [List.length_append,List.length_singleton] at hn; omega
    subst n
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl cs.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] using new s free

def bound (cs : List Nat) (n : Nat) : Nat := if n<cs.length then cs[n]! else n

theorem bound_sound {cs : List Nat} (known : CapsValid cs) {s : Nat → Bool} {n : Nat}
    (free : Free s n) (start width : Nat) (inside : start+width≤n) :
    count s start width ≤ bound cs width := by
  by_cases shorter : width<cs.length
  · have direct := known width shorter (fun j=>s (start+j)) (free_translate free inside)
    simpa only [bound,if_pos shorter,count_translate,Nat.add_zero] using direct
  · simpa only [bound,if_neg shorter] using count_le s start width

theorem upper {cs : List Nat} (known : CapsValid cs) {b : Nat}
    (checked : search (bound cs) cs.length 0 [] (b+1)=false) :
    ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length≤b := by
  intro s free
  apply Nat.le_of_not_lt
  intro large
  have impossible := complete free (bound_sound known free) cs.length 0 [] (b+1)
    (by omega) (by simp) (by omega)
  rw [checked] at impossible
  contradiction

theorem next {cs : List Nat} (known : CapsValid cs) (positive : 0<cs.length) :
    ∀ s : Nat → Bool, Free s cs.length → count s 0 cs.length≤cs[cs.length-1]!+1 := by
  intro s free
  have shorter := known (cs.length-1) (by omega) (fun j=>s (1+j))
    (free_translate free (by omega))
  rw [count_translate,Nat.add_zero] at shorter
  have one : cs.length = (cs.length-1)+1 := by omega
  have head : count s 0 cs.length = (if s 0 then 1 else 0) + count s 1 (cs.length-1) := by
    calc
      count s 0 cs.length = count s 0 ((cs.length-1)+1) := congrArg (count s 0) one
      _ = (if s 0 then 1 else 0) + count s 1 (cs.length-1) := rfl
  cases chosen : s 0 <;> simp [chosen] at head <;> omega

end FourTermInterval.Capped

namespace FourTermInterval.ForwardCapped
open FourTermInterval.Capped

/-- A proved implication from selected bits to excluded bits. -/
structure Rule (width : Nat) where
  required : Nat
  excluded : Nat
  sound : ∀ selection : Nat → Bool, Free selection width →
    (∀ point, required.testBit point = true → selection point = true) →
    ∀ point, excluded.testBit point = true → selection point = false

def Rule.forward (width start step : Nat) (positive : 0 < step)
    (inside : start + 3*step < width) : Rule width where
  required := 2^start ||| 2^(start+step) ||| 2^(start+2*step)
  excluded := 2^(start+3*step)
  sound := by
    intro selection free selected point omitted
    have last : point = start+3*step := by
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at omitted
      omega
    apply Bool.eq_false_iff.mpr
    intro chosen
    apply free start step positive inside
    · apply selected start
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · apply selected (start+step)
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · apply selected (start+2*step)
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · simpa only [last] using chosen

/-- Store literal masks while retaining the original rule's proof. -/
def Rule.cached (row : Rule width) (required excluded : Nat)
    (same : row.required = required ∧ row.excluded = excluded) : Rule width where
  required := required
  excluded := excluded
  sound := by
    rcases same with ⟨rfl, rfl⟩
    exact row.sound

private theorem selected_of_subset {selection : Nat → Bool} {prior required : Nat}
    (subset : prior &&& required = required)
    (past : ∀ point, prior.testBit point = true → selection point = true) :
    ∀ point, required.testBit point = true → selection point = true := by
  intro point present
  have bit := congrArg (fun word : Nat => word.testBit point) subset
  simp only [Nat.testBit_and, present, Bool.and_true] at bit
  exact past point bit

def applyRule (prior banned : Nat) (row : Rule width) : Nat :=
  if prior &&& row.required = row.required then banned ||| row.excluded else banned

theorem applyRule_sound {selection : Nat → Bool} {width prior banned : Nat}
    (free : Free selection width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (row : Rule width) :
    ∀ point, (applyRule prior banned row).testBit point = true → selection point = false := by
  unfold applyRule
  split
  · rename_i subset
    intro point member
    rw [Nat.testBit_or, Bool.or_eq_true] at member
    rcases member with previous | added
    · exact empty point previous
    · exact row.sound selection free (selected_of_subset subset past) point added
  · exact empty

def propagate (prior : Nat) : List (Rule width) → Nat → Nat
  | [], banned => banned
  | row :: rows, banned => propagate prior rows (applyRule prior banned row)

theorem propagate_sound {selection : Nat → Bool} {width prior : Nat}
    (free : Free selection width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (rows : List (Rule width)) (banned : Nat)
    (empty : ∀ point, banned.testBit point = true → selection point = false) :
    ∀ point, (propagate prior rows banned).testBit point = true → selection point = false := by
  induction rows generalizing banned with
  | nil => exact empty
  | cons row rows ih =>
    exact ih (applyRule prior banned row) (applyRule_sound free past empty row)

/-- The table can contain any sound rules. Their proofs justify every exclusion. -/
def search (cap : Nat → Nat) (table : Nat → List (Rule width)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, 0 => true
  | 0, _, _, _, _+1 => false
  | left+1, point, prior, banned, need+1 =>
    decide (need+1 ≤ cap (left+1)) &&
      (search cap table left (point+1) prior banned (need+1) ||
        (!banned.testBit point &&
          search cap table left (point+1) (prior ||| 2^point)
            (propagate (prior ||| 2^point) (table point) banned) need))


theorem reject_split {cap : Nat → Nat} {table : Nat → List (Rule width)}
    {left point prior banned need : Nat}
    (off : search cap table left (point+1) prior banned (need+1) = false)
    (on : search cap table left (point+1) (prior ||| 2^point)
      (propagate (prior ||| 2^point) (table point) banned) need = false) :
    search cap table (left+1) point prior banned (need+1) = false := by
  change (decide (need+1 ≤ cap (left+1)) &&
    (search cap table left (point+1) prior banned (need+1) ||
      (!banned.testBit point && search cap table left (point+1) (prior ||| 2^point)
        (propagate (prior ||| 2^point) (table point) banned) need))) = false
  rw [off, on]
  simp

theorem reject_blocked {cap : Nat → Nat} {table : Nat → List (Rule width)}
    {left point prior banned need : Nat}
    (blocked : banned.testBit point = true)
    (off : search cap table left (point+1) prior banned (need+1) = false) :
    search cap table (left+1) point prior banned (need+1) = false := by
  change (decide (need+1 ≤ cap (left+1)) &&
    (search cap table left (point+1) prior banned (need+1) ||
      (!banned.testBit point && search cap table left (point+1) (prior ||| 2^point)
        (propagate (prior ||| 2^point) (table point) banned) need))) = false
  rw [off, blocked]
  simp

theorem complete {cap : Nat → Nat} {selection : Nat → Bool} {width : Nat}
    (table : Nat → List (Rule width)) (free : Free selection width)
    (bounded : ∀ start length, start+length ≤ width → count selection start length ≤ cap length)
    (remaining start prior banned need : Nat) (inside : start+remaining ≤ width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (enough : need ≤ count selection start remaining) :
    search cap table remaining start prior banned need = true := by
  induction remaining generalizing start prior banned need with
  | zero =>
    have noNeed : need = 0 := by
      simpa only [count] using Nat.eq_zero_of_le_zero enough
    simp only [noNeed, search]
  | succ remaining ih =>
    cases need with
    | zero => rfl
    | succ need =>
      have capacity : need+1 ≤ cap (remaining+1) :=
        Nat.le_trans enough (bounded start (remaining+1) inside)
      simp only [search, capacity, decide_true, Bool.true_and,
        Bool.or_eq_true, Bool.and_eq_true]
      cases chosen : selection start with
      | false =>
        left
        exact ih (start+1) prior banned (need+1) (by omega) past empty
          (by simpa [count, chosen] using enough)
      | true =>
        right
        have allowed : banned.testBit start = false := by
          apply Bool.eq_false_iff.mpr
          intro member
          have impossible := empty start member
          rw [chosen] at impossible
          contradiction
        refine ⟨by simp only [allowed, Bool.not_false], ?_⟩
        have nextPast : ∀ point, (prior ||| 2^start).testBit point = true →
            selection point = true := by
          intro point member
          rw [Nat.testBit_or, Bool.or_eq_true] at member
          rcases member with previous | added
          · exact past point previous
          · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at added
            have same : point = start := by omega
            simpa only [same] using chosen
        have nextEmpty := propagate_sound free nextPast (table start) banned empty
        apply ih (start+1) (prior ||| 2^start)
          (propagate (prior ||| 2^start) (table start) banned) need
          (by omega) nextPast nextEmpty
        simp only [count, chosen, if_true] at enough
        omega

theorem upper {capacities : List Nat} (known : CapsValid capacities) {bound : Nat}
    (table : Nat → List (Rule capacities.length))
    (checked : search (Capped.bound capacities) table capacities.length 0 0 0 (bound+1) = false) :
    ∀ selection : Nat → Bool, Free selection capacities.length →
      count selection 0 capacities.length ≤ bound := by
  intro selection free
  apply Nat.le_of_not_lt
  intro large
  have impossible := complete table free (bound_sound known free)
    capacities.length 0 0 0 (bound+1) (by omega) (by simp) (by simp) (by omega)
  rw [checked] at impossible
  contradiction

end FourTermInterval.ForwardCapped

abbrev forward := FourTermInterval.ForwardCapped.Rule.forward

namespace FourTermInterval.Capped

namespace ForwardCap01

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 1) : count selection 0 1 ≤ 1 :=
  next FourTermInterval.Capped.first (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1] := extend FourTermInterval.Capped.first upper_bound

end ForwardCap01
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap02

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 2) : count selection 0 2 ≤ 2 :=
  next ForwardCap01.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2] := extend ForwardCap01.all upper_bound

end ForwardCap02
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap03

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 3) : count selection 0 3 ≤ 3 :=
  next ForwardCap02.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3] := extend ForwardCap02.all upper_bound

end ForwardCap03
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap04

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 4) :=
  [(forward 4 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 4) :=
  if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else [])) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 4).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3] length := by
  by_cases inside : length < 4
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 4 0 0 0 4 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 4) : count selection 0 4 ≤ 3 := by
  apply ForwardCapped.upper ForwardCap03.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3] := extend ForwardCap03.all upper_bound

end ForwardCap04
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap05

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 5) : count selection 0 5 ≤ 4 :=
  next ForwardCap04.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4] := extend ForwardCap04.all upper_bound

end ForwardCap05
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap06

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 6) : count selection 0 6 ≤ 5 :=
  next ForwardCap05.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5] := extend ForwardCap05.all upper_bound

end ForwardCap06
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap07

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 7) :=
  [(forward 7 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 7) :=
  [(forward 7 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 7) :=
  [(forward 7 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 7 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 7) :=
  [(forward 7 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 7) :=
  if point < 7 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 5 then (if point < 4 then rows03 else rows04) else (if point < 6 then rows05 else []))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 7 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 5 then 3 else (if length < 6 then 4 else 5))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 7).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5] length := by
  by_cases inside : length < 7
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 7 0 0 0 6 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 7) : count selection 0 7 ≤ 5 := by
  apply ForwardCapped.upper ForwardCap06.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5] := extend ForwardCap06.all upper_bound

end ForwardCap07
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap08

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 8) : count selection 0 8 ≤ 6 :=
  next ForwardCap07.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6] := extend ForwardCap07.all upper_bound

end ForwardCap08
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap09

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 9) : count selection 0 9 ≤ 7 :=
  next ForwardCap08.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7] := extend ForwardCap08.all upper_bound

end ForwardCap09
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap10

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 10) : count selection 0 10 ≤ 8 :=
  next ForwardCap09.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] := extend ForwardCap09.all upper_bound

end ForwardCap10
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap11

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 11) :=
  [(forward 11 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 11) :=
  [(forward 11 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 11) :=
  [(forward 11 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 11 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 11) :=
  [(forward 11 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 11 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 11) :=
  [(forward 11 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 11 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 11 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 11) :=
  [(forward 11 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 11 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 11 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 11) :=
  [(forward 11 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 11 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 11) :=
  [(forward 11 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 11) :=
  if point < 11 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 8 then (if point < 6 then rows05 else (if point < 7 then rows06 else rows07)) else (if point < 9 then rows08 else (if point < 10 then rows09 else [])))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 11 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 8 then (if length < 6 then 4 else 5) else (if length < 9 then 6 else (if length < 10 then 7 else 8)))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 11).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] length := by
  by_cases inside : length < 11
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 11 0 0 0 9 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 11) : count selection 0 11 ≤ 8 := by
  apply ForwardCapped.upper ForwardCap10.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] := extend ForwardCap10.all upper_bound

end ForwardCap11
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap12

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 12) :=
  [(forward 12 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 12) :=
  [(forward 12 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 12) :=
  [(forward 12 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 12 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 12) :=
  [(forward 12 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 12 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 12) :=
  [(forward 12 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 12 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 12 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 12) :=
  [(forward 12 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 12 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 12 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 12) :=
  [(forward 12 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 12 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 12 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 12) :=
  [(forward 12 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 12 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 12) :=
  [(forward 12 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 12) :=
  if point < 12 then (if point < 6 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 4 then rows03 else (if point < 5 then rows04 else rows05))) else (if point < 9 then (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)) else (if point < 10 then rows09 else (if point < 11 then rows10 else [])))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 12 then (if length < 6 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 4 then 3 else (if length < 5 then 3 else 4))) else (if length < 9 then (if length < 7 then 5 else (if length < 8 then 5 else 6)) else (if length < 10 then 7 else 8))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 12).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] length := by
  by_cases inside : length < 12
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 12 0 0 0 9 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 12) : count selection 0 12 ≤ 8 := by
  apply ForwardCapped.upper ForwardCap11.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8] := extend ForwardCap11.all upper_bound

end ForwardCap12
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap13

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 13) : count selection 0 13 ≤ 9 :=
  next ForwardCap12.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] := extend ForwardCap12.all upper_bound

end ForwardCap13
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap14

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 14) :=
  [(forward 14 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 14) :=
  [(forward 14 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 14) :=
  [(forward 14 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 14 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 14) :=
  [(forward 14 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 14 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 14) :=
  [(forward 14 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 14 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 14 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 14) :=
  [(forward 14 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 14 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 14 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 14) :=
  [(forward 14 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 14 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 14 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 14 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 14) :=
  [(forward 14 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 14 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 14 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 14 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 14) :=
  [(forward 14 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 14 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 14 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 14) :=
  [(forward 14 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 14 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 14) :=
  [(forward 14 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 14) :=
  if point < 14 then (if point < 7 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 5 then (if point < 4 then rows03 else rows04) else (if point < 6 then rows05 else rows06))) else (if point < 10 then (if point < 8 then rows07 else (if point < 9 then rows08 else rows09)) else (if point < 12 then (if point < 11 then rows10 else rows11) else (if point < 13 then rows12 else [])))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 14 then (if length < 7 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 5 then 3 else (if length < 6 then 4 else 5))) else (if length < 10 then (if length < 8 then 5 else (if length < 9 then 6 else 7)) else (if length < 12 then 8 else (if length < 13 then 8 else 9)))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 14).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] length := by
  by_cases inside : length < 14
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 14 0 0 0 10 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 14) : count selection 0 14 ≤ 9 := by
  apply ForwardCapped.upper ForwardCap13.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9] := extend ForwardCap13.all upper_bound

end ForwardCap14
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap15

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 15) : count selection 0 15 ≤ 10 :=
  next ForwardCap14.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] := extend ForwardCap14.all upper_bound

end ForwardCap15
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap16

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 16) :=
  [(forward 16 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 16) :=
  [(forward 16 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 16) :=
  [(forward 16 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 16 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 16) :=
  [(forward 16 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 16 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 16) :=
  [(forward 16 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 16 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 16 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 16) :=
  [(forward 16 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 16 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 16 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 16) :=
  [(forward 16 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 16 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 16 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 16 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 16) :=
  [(forward 16 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 16 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 16 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 16 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 16) :=
  [(forward 16 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 16 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 16 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 16 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 16 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 16) :=
  [(forward 16 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 16 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 16 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 16 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 16) :=
  [(forward 16 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 16 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 16 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 16) :=
  [(forward 16 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 16 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 16) :=
  [(forward 16 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 16) :=
  if point < 16 then (if point < 8 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else rows07))) else (if point < 12 then (if point < 10 then (if point < 9 then rows08 else rows09) else (if point < 11 then rows10 else rows11)) else (if point < 14 then (if point < 13 then rows12 else rows13) else (if point < 15 then rows14 else [])))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 16 then (if length < 8 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else 5)) else (if length < 12 then (if length < 10 then (if length < 9 then 6 else 7) else 8) else (if length < 14 then (if length < 13 then 8 else 9) else (if length < 15 then 9 else 10)))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 16).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] length := by
  by_cases inside : length < 16
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 16 0 0 0 11 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 16) : count selection 0 16 ≤ 10 := by
  apply ForwardCapped.upper ForwardCap15.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10] := extend ForwardCap15.all upper_bound

end ForwardCap16
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap17

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 17) : count selection 0 17 ≤ 11 :=
  next ForwardCap16.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] := extend ForwardCap16.all upper_bound

end ForwardCap17
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap18

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 18) :=
  [(forward 18 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 18) :=
  [(forward 18 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 18) :=
  [(forward 18 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 18 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 18) :=
  [(forward 18 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 18 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 18) :=
  [(forward 18 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 18 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 18 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 18) :=
  [(forward 18 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 18 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 18 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 18) :=
  [(forward 18 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 18 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 18 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 18 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 18) :=
  [(forward 18 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 18 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 18 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 18 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 18) :=
  [(forward 18 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 18 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 18 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 18 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 18 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 18) :=
  [(forward 18 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 18 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 18 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 18 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 18 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 18) :=
  [(forward 18 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 18 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 18 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 18 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 18 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 18) :=
  [(forward 18 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 18 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 18 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 18 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 18) :=
  [(forward 18 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 18 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 18 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 18) :=
  [(forward 18 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 18 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 18) :=
  [(forward 18 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 18) :=
  if point < 18 then (if point < 9 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)))) else (if point < 13 then (if point < 11 then (if point < 10 then rows09 else rows10) else (if point < 12 then rows11 else rows12)) else (if point < 15 then (if point < 14 then rows13 else rows14) else (if point < 16 then rows15 else (if point < 17 then rows16 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 18 then (if length < 9 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else (if length < 7 then 5 else (if length < 8 then 5 else 6)))) else (if length < 13 then (if length < 11 then (if length < 10 then 7 else 8) else 8) else (if length < 15 then 9 else (if length < 16 then 10 else (if length < 17 then 10 else 11))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 18).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] length := by
  by_cases inside : length < 18
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 18 0 0 0 12 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 18) : count selection 0 18 ≤ 11 := by
  apply ForwardCapped.upper ForwardCap17.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11] := extend ForwardCap17.all upper_bound

end ForwardCap18
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap19

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 19) : count selection 0 19 ≤ 12 :=
  next ForwardCap18.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] := extend ForwardCap18.all upper_bound

end ForwardCap19
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap20

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 20) :=
  [(forward 20 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 20) :=
  [(forward 20 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 20) :=
  [(forward 20 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 20 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 20) :=
  [(forward 20 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 20 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 20) :=
  [(forward 20 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 20 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 20 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 20) :=
  [(forward 20 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 20 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 20 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 20) :=
  [(forward 20 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 20 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 20 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 20 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 20) :=
  [(forward 20 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 20 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 20 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 20 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 20) :=
  [(forward 20 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 20 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 20 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 20 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 20 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 20) :=
  [(forward 20 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 20 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 20 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 20 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 20 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 20) :=
  [(forward 20 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 20 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 20 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 20 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 20 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 20 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 20) :=
  [(forward 20 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 20 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 20 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 20 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 20 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 20 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 20) :=
  [(forward 20 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 20 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 20 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 20 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 20 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 20) :=
  [(forward 20 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 20 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 20 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 20 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 20) :=
  [(forward 20 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 20 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 20 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 20) :=
  [(forward 20 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 20 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 20) :=
  [(forward 20 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 20) :=
  if point < 20 then (if point < 10 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 7 then (if point < 6 then rows05 else rows06) else (if point < 8 then rows07 else (if point < 9 then rows08 else rows09)))) else (if point < 15 then (if point < 12 then (if point < 11 then rows10 else rows11) else (if point < 13 then rows12 else (if point < 14 then rows13 else rows14))) else (if point < 17 then (if point < 16 then rows15 else rows16) else (if point < 18 then rows17 else (if point < 19 then rows18 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 20 then (if length < 10 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 7 then (if length < 6 then 4 else 5) else (if length < 8 then 5 else (if length < 9 then 6 else 7)))) else (if length < 15 then (if length < 12 then 8 else (if length < 13 then 8 else 9)) else (if length < 17 then 10 else (if length < 18 then 11 else (if length < 19 then 11 else 12))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 20).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] length := by
  by_cases inside : length < 20
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 20 0 0 0 13 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 20) : count selection 0 20 ≤ 12 := by
  apply ForwardCapped.upper ForwardCap19.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12] := extend ForwardCap19.all upper_bound

end ForwardCap20
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap21

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 21) : count selection 0 21 ≤ 13 :=
  next ForwardCap20.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] := extend ForwardCap20.all upper_bound

end ForwardCap21
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap22

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 22) :=
  [(forward 22 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 22) :=
  [(forward 22 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 22) :=
  [(forward 22 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 22 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 22) :=
  [(forward 22 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 22 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 22) :=
  [(forward 22 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 22 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 22 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 22) :=
  [(forward 22 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 22 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 22 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 22) :=
  [(forward 22 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 22 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 22 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 22 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 22) :=
  [(forward 22 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 22 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 22 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 22 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 22) :=
  [(forward 22 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 22 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 22 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 22 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 22 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 22) :=
  [(forward 22 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 22 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 22 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 22 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 22 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 22) :=
  [(forward 22 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 22 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 22 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 22 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 22 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 22 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 22) :=
  [(forward 22 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 22 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 22 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 22 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 22 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 22 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 22) :=
  [(forward 22 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 22 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 22 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 22 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 22 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 22 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 22 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 22) :=
  [(forward 22 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 22 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 22 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 22 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 22 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 22 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 22) :=
  [(forward 22 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 22 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 22 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 22 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 22 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 22) :=
  [(forward 22 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 22 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 22 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 22 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 22) :=
  [(forward 22 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 22 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 22 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 22) :=
  [(forward 22 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 22 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 22) :=
  [(forward 22 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 22) :=
  if point < 22 then (if point < 11 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 8 then (if point < 6 then rows05 else (if point < 7 then rows06 else rows07)) else (if point < 9 then rows08 else (if point < 10 then rows09 else rows10)))) else (if point < 16 then (if point < 13 then (if point < 12 then rows11 else rows12) else (if point < 14 then rows13 else (if point < 15 then rows14 else rows15))) else (if point < 19 then (if point < 17 then rows16 else (if point < 18 then rows17 else rows18)) else (if point < 20 then rows19 else (if point < 21 then rows20 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 22 then (if length < 11 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 8 then (if length < 6 then 4 else 5) else (if length < 9 then 6 else (if length < 10 then 7 else 8)))) else (if length < 16 then (if length < 13 then 8 else (if length < 14 then 9 else (if length < 15 then 9 else 10))) else (if length < 19 then (if length < 17 then 10 else 11) else (if length < 20 then 12 else (if length < 21 then 12 else 13))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 22).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] length := by
  by_cases inside : length < 22
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 22 0 0 0 14 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 22) : count selection 0 22 ≤ 13 := by
  apply ForwardCapped.upper ForwardCap21.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13] := extend ForwardCap21.all upper_bound

end ForwardCap22
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap23

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 23) : count selection 0 23 ≤ 14 :=
  next ForwardCap22.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] := extend ForwardCap22.all upper_bound

end ForwardCap23
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap24

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 24) :=
  [(forward 24 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 24) :=
  [(forward 24 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 24) :=
  [(forward 24 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 24 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 24) :=
  [(forward 24 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 24 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 24) :=
  [(forward 24 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 24 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 24 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 24) :=
  [(forward 24 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 24 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 24 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 24) :=
  [(forward 24 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 24 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 24 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 24 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 24) :=
  [(forward 24 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 24 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 24 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 24 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 24) :=
  [(forward 24 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 24 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 24 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 24 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 24 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 24) :=
  [(forward 24 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 24 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 24 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 24 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 24 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 24) :=
  [(forward 24 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 24 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 24 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 24 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 24 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 24 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 24) :=
  [(forward 24 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 24 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 24 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 24 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 24 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 24 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 24) :=
  [(forward 24 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 24 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 24 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 24 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 24 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 24 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 24 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 24) :=
  [(forward 24 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 24 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 24 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 24 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 24 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 24 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 24 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 24) :=
  [(forward 24 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 24 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 24 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 24 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 24 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 24 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 24 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 24) :=
  [(forward 24 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 24 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 24 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 24 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 24 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 24 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 24) :=
  [(forward 24 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 24 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 24 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 24 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 24 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 24) :=
  [(forward 24 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 24 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 24 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 24 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 24) :=
  [(forward 24 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 24 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 24 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 24) :=
  [(forward 24 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 24 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 24) :=
  [(forward 24 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 24) :=
  if point < 24 then (if point < 12 then (if point < 6 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 4 then rows03 else (if point < 5 then rows04 else rows05))) else (if point < 9 then (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)) else (if point < 10 then rows09 else (if point < 11 then rows10 else rows11)))) else (if point < 18 then (if point < 15 then (if point < 13 then rows12 else (if point < 14 then rows13 else rows14)) else (if point < 16 then rows15 else (if point < 17 then rows16 else rows17))) else (if point < 21 then (if point < 19 then rows18 else (if point < 20 then rows19 else rows20)) else (if point < 22 then rows21 else (if point < 23 then rows22 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 24 then (if length < 12 then (if length < 6 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 4 then 3 else (if length < 5 then 3 else 4))) else (if length < 9 then (if length < 7 then 5 else (if length < 8 then 5 else 6)) else (if length < 10 then 7 else 8))) else (if length < 18 then (if length < 15 then (if length < 13 then 8 else 9) else (if length < 16 then 10 else (if length < 17 then 10 else 11))) else (if length < 21 then (if length < 19 then 11 else 12) else (if length < 22 then 13 else (if length < 23 then 13 else 14))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 24).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] length := by
  by_cases inside : length < 24
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 24 0 0 0 15 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 24) : count selection 0 24 ≤ 14 := by
  apply ForwardCapped.upper ForwardCap23.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14] := extend ForwardCap23.all upper_bound

end ForwardCap24
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap25

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 25) : count selection 0 25 ≤ 15 :=
  next ForwardCap24.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15] := extend ForwardCap24.all upper_bound

end ForwardCap25
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap26

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 26) :=
  [(forward 26 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 26) :=
  [(forward 26 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 26) :=
  [(forward 26 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 26 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 26) :=
  [(forward 26 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 26 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 26) :=
  [(forward 26 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 26 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 26 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 26) :=
  [(forward 26 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 26 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 26 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 26) :=
  [(forward 26 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 26 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 26 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 26 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 26) :=
  [(forward 26 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 26 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 26 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 26 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 26) :=
  [(forward 26 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 26 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 26 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 26 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 26 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 26) :=
  [(forward 26 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 26 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 26 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 26 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 26 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 26) :=
  [(forward 26 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 26 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 26 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 26 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 26 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 26 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 26) :=
  [(forward 26 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 26 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 26 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 26 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 26 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 26 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 26) :=
  [(forward 26 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 26 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 26 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 26 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 26 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 26 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 26 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 26) :=
  [(forward 26 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 26 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 26 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 26 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 26 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 26 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 26 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 26) :=
  [(forward 26 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 26 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 26 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 26 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 26 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 26 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 26 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 26 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 26) :=
  [(forward 26 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 26 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 26 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 26 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 26 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 26 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 26 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 26 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 26) :=
  [(forward 26 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 26 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 26 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 26 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 26 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 26 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 26 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 26) :=
  [(forward 26 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 26 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 26 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 26 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 26 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 26 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 26) :=
  [(forward 26 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 26 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 26 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 26 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 26 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 26) :=
  [(forward 26 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 26 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 26 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 26 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 26) :=
  [(forward 26 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 26 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 26 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 26) :=
  [(forward 26 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 26 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 26) :=
  [(forward 26 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 26) :=
  if point < 26 then (if point < 13 then (if point < 6 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 4 then rows03 else (if point < 5 then rows04 else rows05))) else (if point < 9 then (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)) else (if point < 11 then (if point < 10 then rows09 else rows10) else (if point < 12 then rows11 else rows12)))) else (if point < 19 then (if point < 16 then (if point < 14 then rows13 else (if point < 15 then rows14 else rows15)) else (if point < 17 then rows16 else (if point < 18 then rows17 else rows18))) else (if point < 22 then (if point < 20 then rows19 else (if point < 21 then rows20 else rows21)) else (if point < 24 then (if point < 23 then rows22 else rows23) else (if point < 25 then rows24 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 26 then (if length < 13 then (if length < 6 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 4 then 3 else (if length < 5 then 3 else 4))) else (if length < 9 then (if length < 7 then 5 else (if length < 8 then 5 else 6)) else (if length < 11 then (if length < 10 then 7 else 8) else 8))) else (if length < 19 then (if length < 16 then (if length < 14 then 9 else (if length < 15 then 9 else 10)) else (if length < 17 then 10 else 11)) else (if length < 22 then (if length < 20 then 12 else (if length < 21 then 12 else 13)) else (if length < 24 then (if length < 23 then 13 else 14) else (if length < 25 then 14 else 15))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 26).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15] length := by
  by_cases inside : length < 26
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 26 0 0 0 16 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 26) : count selection 0 26 ≤ 15 := by
  apply ForwardCapped.upper ForwardCap25.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15] := extend ForwardCap25.all upper_bound

end ForwardCap26
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap27

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 27) : count selection 0 27 ≤ 16 :=
  next ForwardCap26.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16] := extend ForwardCap26.all upper_bound

end ForwardCap27
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap28

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 28) : count selection 0 28 ≤ 17 :=
  next ForwardCap27.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17] := extend ForwardCap27.all upper_bound

end ForwardCap28
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap29

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 29) :=
  [(forward 29 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 29) :=
  [(forward 29 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 29) :=
  [(forward 29 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 29 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 29) :=
  [(forward 29 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 29 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 29) :=
  [(forward 29 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 29 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 29 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 29) :=
  [(forward 29 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 29 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 29 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 29) :=
  [(forward 29 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 29 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 29 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 29 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 29) :=
  [(forward 29 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 29 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 29 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 29 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 29) :=
  [(forward 29 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 29 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 29 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 29 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 29 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 29) :=
  [(forward 29 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 29 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 29 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 29 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 29 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 29) :=
  [(forward 29 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 29 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 29 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 29 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 29 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 29 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 29) :=
  [(forward 29 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 29 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 29 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 29 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 29 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 29 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 29) :=
  [(forward 29 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 29 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 29 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 29 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 29 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 29 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 29 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 29) :=
  [(forward 29 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 29 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 29 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 29 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 29 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 29 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 29 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 29) :=
  [(forward 29 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 29 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 29 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 29 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 29 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 29 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 29 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 29 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 29) :=
  [(forward 29 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 29 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 29 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 29 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 29 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 29 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 29 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 29 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 29) :=
  [(forward 29 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 29 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 29 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 29 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 29 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 29 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 29 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 29 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 29 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 29) :=
  [(forward 29 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 29 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 29 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 29 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 29 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 29 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 29 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 29 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 29 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 29) :=
  [(forward 29 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 29 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 29 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 29 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 29 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 29 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 29 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 29 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 29) :=
  [(forward 29 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 29 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 29 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 29 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 29 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 29 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 29 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 29) :=
  [(forward 29 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 29 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 29 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 29 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 29 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 29 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 29) :=
  [(forward 29 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 29 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 29 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 29 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 29 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 29) :=
  [(forward 29 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 29 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 29 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 29 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 29) :=
  [(forward 29 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 29 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 29 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 29) :=
  [(forward 29 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 29 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 29) :=
  [(forward 29 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 29) :=
  if point < 29 then (if point < 14 then (if point < 7 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 5 then (if point < 4 then rows03 else rows04) else (if point < 6 then rows05 else rows06))) else (if point < 10 then (if point < 8 then rows07 else (if point < 9 then rows08 else rows09)) else (if point < 12 then (if point < 11 then rows10 else rows11) else (if point < 13 then rows12 else rows13)))) else (if point < 21 then (if point < 17 then (if point < 15 then rows14 else (if point < 16 then rows15 else rows16)) else (if point < 19 then (if point < 18 then rows17 else rows18) else (if point < 20 then rows19 else rows20))) else (if point < 25 then (if point < 23 then (if point < 22 then rows21 else rows22) else (if point < 24 then rows23 else rows24)) else (if point < 27 then (if point < 26 then rows25 else rows26) else (if point < 28 then rows27 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 29 then (if length < 14 then (if length < 7 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 5 then 3 else (if length < 6 then 4 else 5))) else (if length < 10 then (if length < 8 then 5 else (if length < 9 then 6 else 7)) else (if length < 12 then 8 else (if length < 13 then 8 else 9)))) else (if length < 21 then (if length < 17 then (if length < 15 then 9 else 10) else (if length < 19 then 11 else 12)) else (if length < 25 then (if length < 23 then 13 else 14) else (if length < 27 then 15 else (if length < 28 then 16 else 17))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 29).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17] length := by
  by_cases inside : length < 29
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 29 0 0 0 18 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 29) : count selection 0 29 ≤ 17 := by
  apply ForwardCapped.upper ForwardCap28.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17] := extend ForwardCap28.all upper_bound

end ForwardCap29
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap30

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 30) : count selection 0 30 ≤ 18 :=
  next ForwardCap29.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18] := extend ForwardCap29.all upper_bound

end ForwardCap30
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap31

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 31) :=
  [(forward 31 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 31) :=
  [(forward 31 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 31) :=
  [(forward 31 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 31 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 31) :=
  [(forward 31 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 31 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 31) :=
  [(forward 31 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 31 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 31 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 31) :=
  [(forward 31 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 31 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 31 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 31) :=
  [(forward 31 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 31 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 31 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 31 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 31) :=
  [(forward 31 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 31 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 31 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 31 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 31) :=
  [(forward 31 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 31 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 31 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 31 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 31 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 31) :=
  [(forward 31 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 31 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 31 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 31 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 31 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 31) :=
  [(forward 31 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 31 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 31 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 31 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 31 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 31 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 31) :=
  [(forward 31 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 31 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 31 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 31 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 31 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 31 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 31) :=
  [(forward 31 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 31 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 31 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 31 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 31 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 31 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 31 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 31) :=
  [(forward 31 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 31 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 31 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 31 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 31 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 31 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 31 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 31) :=
  [(forward 31 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 31 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 31 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 31 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 31 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 31 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 31 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 31 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 31) :=
  [(forward 31 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 31 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 31 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 31 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 31 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 31 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 31 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 31 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 31) :=
  [(forward 31 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 31 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 31 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 31 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 31 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 31 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 31 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 31 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 31 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 31) :=
  [(forward 31 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 31 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 31 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 31 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 31 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 31 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 31 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 31 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 31 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 31) :=
  [(forward 31 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 31 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 31 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 31 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 31 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 31 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 31 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 31 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 31 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 31 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 31) :=
  [(forward 31 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 31 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 31 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 31 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 31 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 31 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 31 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 31 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 31 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 31) :=
  [(forward 31 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 31 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 31 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 31 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 31 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 31 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 31 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 31 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 31) :=
  [(forward 31 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 31 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 31 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 31 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 31 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 31 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 31 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 31) :=
  [(forward 31 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 31 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 31 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 31 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 31 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 31 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 31) :=
  [(forward 31 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 31 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 31 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 31 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 31 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 31) :=
  [(forward 31 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 31 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 31 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 31 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 31) :=
  [(forward 31 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 31 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 31 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 31) :=
  [(forward 31 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 31 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 31) :=
  [(forward 31 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 31) :=
  if point < 31 then (if point < 15 then (if point < 7 then (if point < 3 then (if point < 1 then [] else (if point < 2 then [] else rows02)) else (if point < 5 then (if point < 4 then rows03 else rows04) else (if point < 6 then rows05 else rows06))) else (if point < 11 then (if point < 9 then (if point < 8 then rows07 else rows08) else (if point < 10 then rows09 else rows10)) else (if point < 13 then (if point < 12 then rows11 else rows12) else (if point < 14 then rows13 else rows14)))) else (if point < 23 then (if point < 19 then (if point < 17 then (if point < 16 then rows15 else rows16) else (if point < 18 then rows17 else rows18)) else (if point < 21 then (if point < 20 then rows19 else rows20) else (if point < 22 then rows21 else rows22))) else (if point < 27 then (if point < 25 then (if point < 24 then rows23 else rows24) else (if point < 26 then rows25 else rows26)) else (if point < 29 then (if point < 28 then rows27 else rows28) else (if point < 30 then rows29 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 31 then (if length < 15 then (if length < 7 then (if length < 3 then (if length < 1 then 0 else (if length < 2 then 1 else 2)) else (if length < 5 then 3 else (if length < 6 then 4 else 5))) else (if length < 11 then (if length < 9 then (if length < 8 then 5 else 6) else (if length < 10 then 7 else 8)) else (if length < 13 then 8 else 9))) else (if length < 23 then (if length < 19 then (if length < 17 then 10 else 11) else (if length < 21 then 12 else 13)) else (if length < 27 then (if length < 25 then 14 else 15) else (if length < 29 then (if length < 28 then 16 else 17) else (if length < 30 then 17 else 18))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 31).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18] length := by
  by_cases inside : length < 31
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 31 0 0 0 19 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 31) : count selection 0 31 ≤ 18 := by
  apply ForwardCapped.upper ForwardCap30.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18] := extend ForwardCap30.all upper_bound

end ForwardCap31
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap32

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 32) :=
  [(forward 32 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 32) :=
  [(forward 32 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 32) :=
  [(forward 32 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 32 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 32) :=
  [(forward 32 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 32 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 32) :=
  [(forward 32 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 32 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 32 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 32) :=
  [(forward 32 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 32 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 32 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 32) :=
  [(forward 32 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 32 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 32 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 32 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 32) :=
  [(forward 32 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 32 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 32 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 32 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 32) :=
  [(forward 32 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 32 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 32 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 32 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 32 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 32) :=
  [(forward 32 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 32 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 32 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 32 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 32 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 32) :=
  [(forward 32 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 32 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 32 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 32 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 32 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 32 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 32) :=
  [(forward 32 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 32 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 32 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 32 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 32 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 32 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 32) :=
  [(forward 32 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 32 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 32 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 32 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 32 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 32 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 32 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 32) :=
  [(forward 32 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 32 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 32 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 32 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 32 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 32 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 32 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 32) :=
  [(forward 32 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 32 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 32 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 32 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 32 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 32 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 32 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 32 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 32) :=
  [(forward 32 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 32 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 32 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 32 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 32 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 32 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 32 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 32 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 32) :=
  [(forward 32 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 32 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 32 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 32 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 32 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 32 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 32 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 32 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 32 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 32) :=
  [(forward 32 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 32 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 32 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 32 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 32 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 32 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 32 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 32 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 32 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 32) :=
  [(forward 32 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 32 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 32 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 32 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 32 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 32 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 32 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 32 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 32 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 32 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 32) :=
  [(forward 32 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 32 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 32 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 32 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 32 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 32 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 32 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 32 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 32 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 32 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 32) :=
  [(forward 32 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 32 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 32 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 32 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 32 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 32 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 32 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 32 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 32 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 32) :=
  [(forward 32 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 32 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 32 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 32 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 32 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 32 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 32 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 32 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 32) :=
  [(forward 32 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 32 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 32 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 32 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 32 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 32 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 32 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 32) :=
  [(forward 32 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 32 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 32 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 32 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 32 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 32 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 32) :=
  [(forward 32 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 32 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 32 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 32 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 32 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 32) :=
  [(forward 32 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 32 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 32 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 32 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 32) :=
  [(forward 32 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 32 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 32 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 32) :=
  [(forward 32 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 32 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 32) :=
  [(forward 32 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 32) :=
  if point < 32 then (if point < 16 then (if point < 8 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else rows07))) else (if point < 12 then (if point < 10 then (if point < 9 then rows08 else rows09) else (if point < 11 then rows10 else rows11)) else (if point < 14 then (if point < 13 then rows12 else rows13) else (if point < 15 then rows14 else rows15)))) else (if point < 24 then (if point < 20 then (if point < 18 then (if point < 17 then rows16 else rows17) else (if point < 19 then rows18 else rows19)) else (if point < 22 then (if point < 21 then rows20 else rows21) else (if point < 23 then rows22 else rows23))) else (if point < 28 then (if point < 26 then (if point < 25 then rows24 else rows25) else (if point < 27 then rows26 else rows27)) else (if point < 30 then (if point < 29 then rows28 else rows29) else (if point < 31 then rows30 else []))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 32 then (if length < 16 then (if length < 8 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else 5)) else (if length < 12 then (if length < 10 then (if length < 9 then 6 else 7) else 8) else (if length < 14 then (if length < 13 then 8 else 9) else (if length < 15 then 9 else 10)))) else (if length < 24 then (if length < 20 then (if length < 18 then (if length < 17 then 10 else 11) else (if length < 19 then 11 else 12)) else (if length < 22 then (if length < 21 then 12 else 13) else (if length < 23 then 13 else 14))) else (if length < 28 then (if length < 26 then (if length < 25 then 14 else 15) else (if length < 27 then 15 else 16)) else (if length < 30 then 17 else 18)))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 32).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18] length := by
  by_cases inside : length < 32
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 32 0 0 0 19 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 32) : count selection 0 32 ≤ 18 := by
  apply ForwardCapped.upper ForwardCap31.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18] := extend ForwardCap31.all upper_bound

end ForwardCap32
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap33

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 33) : count selection 0 33 ≤ 19 :=
  next ForwardCap32.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19] := extend ForwardCap32.all upper_bound

end ForwardCap33
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap34

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 34) : count selection 0 34 ≤ 20 :=
  next ForwardCap33.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20] := extend ForwardCap33.all upper_bound

end ForwardCap34
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap35

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 35) :=
  [(forward 35 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 35) :=
  [(forward 35 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 35) :=
  [(forward 35 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 35 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 35) :=
  [(forward 35 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 35 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 35) :=
  [(forward 35 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 35 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 35 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 35) :=
  [(forward 35 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 35 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 35 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 35) :=
  [(forward 35 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 35 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 35 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 35 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 35) :=
  [(forward 35 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 35 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 35 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 35 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 35) :=
  [(forward 35 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 35 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 35 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 35 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 35 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 35) :=
  [(forward 35 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 35 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 35 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 35 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 35 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 35) :=
  [(forward 35 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 35 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 35 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 35 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 35 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 35 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 35) :=
  [(forward 35 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 35 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 35 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 35 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 35 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 35 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 35) :=
  [(forward 35 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 35 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 35 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 35 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 35 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 35 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 35 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 35) :=
  [(forward 35 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 35 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 35 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 35 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 35 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 35 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 35 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 35) :=
  [(forward 35 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 35 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 35 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 35 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 35 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 35 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 35 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 35 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 35) :=
  [(forward 35 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 35 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 35 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 35 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 35 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 35 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 35 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 35 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 35) :=
  [(forward 35 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 35 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 35 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 35 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 35 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 35 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 35 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 35 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 35 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 35) :=
  [(forward 35 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 35 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 35 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 35 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 35 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 35 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 35 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 35 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 35 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 35) :=
  [(forward 35 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 35 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 35 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 35 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 35 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 35 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 35 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 35 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 35 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 35 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 35) :=
  [(forward 35 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 35 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 35 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 35 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 35 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 35 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 35 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 35 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 35 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 35 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 35) :=
  [(forward 35 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 35 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 35 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 35 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 35 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 35 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 35 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 35 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 35 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 35 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 35 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 35) :=
  [(forward 35 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 35 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 35 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 35 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 35 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 35 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 35 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 35 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 35 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 35 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 35 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 35) :=
  [(forward 35 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 35 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 35 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 35 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 35 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 35 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 35 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 35 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 35 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 35 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 35) :=
  [(forward 35 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 35 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 35 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 35 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 35 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 35 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 35 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 35 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 35 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 35) :=
  [(forward 35 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 35 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 35 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 35 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 35 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 35 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 35 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 35 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 35) :=
  [(forward 35 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 35 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 35 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 35 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 35 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 35 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 35 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 35) :=
  [(forward 35 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 35 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 35 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 35 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 35 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 35 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 35) :=
  [(forward 35 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 35 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 35 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 35 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 35 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 35) :=
  [(forward 35 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 35 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 35 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 35 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 35) :=
  [(forward 35 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 35 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 35 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 35) :=
  [(forward 35 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 35 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 35) :=
  [(forward 35 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 35) :=
  if point < 35 then (if point < 17 then (if point < 8 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else rows07))) else (if point < 12 then (if point < 10 then (if point < 9 then rows08 else rows09) else (if point < 11 then rows10 else rows11)) else (if point < 14 then (if point < 13 then rows12 else rows13) else (if point < 15 then rows14 else (if point < 16 then rows15 else rows16))))) else (if point < 26 then (if point < 21 then (if point < 19 then (if point < 18 then rows17 else rows18) else (if point < 20 then rows19 else rows20)) else (if point < 23 then (if point < 22 then rows21 else rows22) else (if point < 24 then rows23 else (if point < 25 then rows24 else rows25)))) else (if point < 30 then (if point < 28 then (if point < 27 then rows26 else rows27) else (if point < 29 then rows28 else rows29)) else (if point < 32 then (if point < 31 then rows30 else rows31) else (if point < 33 then rows32 else (if point < 34 then rows33 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 35 then (if length < 17 then (if length < 8 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else 5)) else (if length < 12 then (if length < 10 then (if length < 9 then 6 else 7) else 8) else (if length < 14 then (if length < 13 then 8 else 9) else (if length < 15 then 9 else 10)))) else (if length < 26 then (if length < 21 then (if length < 19 then 11 else 12) else (if length < 23 then 13 else (if length < 24 then 14 else (if length < 25 then 14 else 15)))) else (if length < 30 then (if length < 28 then (if length < 27 then 15 else 16) else 17) else (if length < 32 then 18 else (if length < 33 then 18 else (if length < 34 then 19 else 20)))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 35).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20] length := by
  by_cases inside : length < 35
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 35 0 0 0 21 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 35) : count selection 0 35 ≤ 20 := by
  apply ForwardCapped.upper ForwardCap34.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20] := extend ForwardCap34.all upper_bound

end ForwardCap35
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap36

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 36) :=
  [(forward 36 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 36) :=
  [(forward 36 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 36) :=
  [(forward 36 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 36 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 36) :=
  [(forward 36 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 36 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 36) :=
  [(forward 36 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 36 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 36 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 36) :=
  [(forward 36 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 36 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 36 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 36) :=
  [(forward 36 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 36 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 36 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 36 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 36) :=
  [(forward 36 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 36 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 36 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 36 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 36) :=
  [(forward 36 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 36 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 36 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 36 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 36 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 36) :=
  [(forward 36 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 36 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 36 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 36 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 36 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 36) :=
  [(forward 36 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 36 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 36 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 36 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 36 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 36 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 36) :=
  [(forward 36 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 36 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 36 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 36 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 36 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 36 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 36) :=
  [(forward 36 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 36 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 36 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 36 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 36 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 36 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 36 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 36) :=
  [(forward 36 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 36 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 36 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 36 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 36 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 36 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 36 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 36) :=
  [(forward 36 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 36 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 36 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 36 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 36 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 36 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 36 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 36 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 36) :=
  [(forward 36 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 36 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 36 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 36 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 36 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 36 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 36 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 36 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 36) :=
  [(forward 36 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 36 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 36 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 36 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 36 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 36 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 36 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 36 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 36 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 36) :=
  [(forward 36 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 36 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 36 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 36 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 36 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 36 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 36 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 36 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 36 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 36) :=
  [(forward 36 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 36 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 36 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 36 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 36 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 36 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 36 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 36 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 36 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 36 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 36) :=
  [(forward 36 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 36 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 36 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 36 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 36 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 36 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 36 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 36 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 36 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 36 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 36) :=
  [(forward 36 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 36 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 36 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 36 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 36 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 36 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 36 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 36 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 36 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 36 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 36 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 36) :=
  [(forward 36 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 36 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 36 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 36 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 36 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 36 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 36 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 36 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 36 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 36 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 36 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 36) :=
  [(forward 36 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 36 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 36 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 36 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 36 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 36 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 36 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 36 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 36 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 36 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 36 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 36) :=
  [(forward 36 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 36 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 36 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 36 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 36 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 36 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 36 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 36 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 36 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 36 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 36) :=
  [(forward 36 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 36 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 36 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 36 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 36 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 36 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 36 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 36 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 36 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 36) :=
  [(forward 36 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 36 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 36 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 36 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 36 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 36 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 36 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 36 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 36) :=
  [(forward 36 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 36 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 36 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 36 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 36 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 36 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 36 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 36) :=
  [(forward 36 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 36 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 36 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 36 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 36 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 36 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 36) :=
  [(forward 36 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 36 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 36 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 36 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 36 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 36) :=
  [(forward 36 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 36 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 36 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 36 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 36) :=
  [(forward 36 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 36 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 36 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 36) :=
  [(forward 36 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 36 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 36) :=
  [(forward 36 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 36) :=
  if point < 36 then (if point < 18 then (if point < 9 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)))) else (if point < 13 then (if point < 11 then (if point < 10 then rows09 else rows10) else (if point < 12 then rows11 else rows12)) else (if point < 15 then (if point < 14 then rows13 else rows14) else (if point < 16 then rows15 else (if point < 17 then rows16 else rows17))))) else (if point < 27 then (if point < 22 then (if point < 20 then (if point < 19 then rows18 else rows19) else (if point < 21 then rows20 else rows21)) else (if point < 24 then (if point < 23 then rows22 else rows23) else (if point < 25 then rows24 else (if point < 26 then rows25 else rows26)))) else (if point < 31 then (if point < 29 then (if point < 28 then rows27 else rows28) else (if point < 30 then rows29 else rows30)) else (if point < 33 then (if point < 32 then rows31 else rows32) else (if point < 34 then rows33 else (if point < 35 then rows34 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 36 then (if length < 18 then (if length < 9 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else (if length < 7 then 5 else (if length < 8 then 5 else 6)))) else (if length < 13 then (if length < 11 then (if length < 10 then 7 else 8) else 8) else (if length < 15 then 9 else (if length < 16 then 10 else (if length < 17 then 10 else 11))))) else (if length < 27 then (if length < 22 then (if length < 20 then (if length < 19 then 11 else 12) else (if length < 21 then 12 else 13)) else (if length < 24 then (if length < 23 then 13 else 14) else (if length < 25 then 14 else 15))) else (if length < 31 then (if length < 29 then (if length < 28 then 16 else 17) else (if length < 30 then 17 else 18)) else (if length < 33 then 18 else (if length < 34 then 19 else 20))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 36).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20] length := by
  by_cases inside : length < 36
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 36 0 0 0 21 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 36) : count selection 0 36 ≤ 20 := by
  apply ForwardCapped.upper ForwardCap35.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20] := extend ForwardCap35.all upper_bound

end ForwardCap36
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap37

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 37) : count selection 0 37 ≤ 21 :=
  next ForwardCap36.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21] := extend ForwardCap36.all upper_bound

end ForwardCap37
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap38

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 38) :=
  [(forward 38 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 38) :=
  [(forward 38 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 38) :=
  [(forward 38 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 38 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 38) :=
  [(forward 38 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 38 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 38) :=
  [(forward 38 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 38 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 38 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 38) :=
  [(forward 38 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 38 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 38 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 38) :=
  [(forward 38 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 38 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 38 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 38 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 38) :=
  [(forward 38 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 38 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 38 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 38 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 38) :=
  [(forward 38 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 38 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 38 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 38 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 38 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 38) :=
  [(forward 38 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 38 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 38 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 38 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 38 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 38) :=
  [(forward 38 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 38 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 38 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 38 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 38 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 38 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 38) :=
  [(forward 38 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 38 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 38 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 38 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 38 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 38 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 38) :=
  [(forward 38 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 38 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 38 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 38 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 38 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 38 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 38 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 38) :=
  [(forward 38 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 38 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 38 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 38 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 38 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 38 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 38 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 38) :=
  [(forward 38 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 38 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 38 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 38 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 38 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 38 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 38 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 38 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 38) :=
  [(forward 38 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 38 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 38 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 38 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 38 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 38 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 38 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 38 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 38) :=
  [(forward 38 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 38 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 38 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 38 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 38 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 38 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 38 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 38 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 38 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 38) :=
  [(forward 38 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 38 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 38 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 38 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 38 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 38 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 38 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 38 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 38 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 38) :=
  [(forward 38 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 38 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 38 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 38 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 38 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 38 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 38 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 38 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 38 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 38 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 38) :=
  [(forward 38 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 38 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 38 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 38 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 38 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 38 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 38 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 38 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 38 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 38 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 38) :=
  [(forward 38 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 38 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 38 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 38 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 38 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 38 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 38 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 38 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 38 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 38 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 38 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 38) :=
  [(forward 38 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 38 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 38 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 38 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 38 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 38 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 38 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 38 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 38 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 38 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 38 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 38) :=
  [(forward 38 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 38 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 38 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 38 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 38 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 38 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 38 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 38 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 38 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 38 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 38 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel),
   (forward 38 0 12 (by decide +kernel) (by decide +kernel)).cached 16781313 68719476736 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 38) :=
  [(forward 38 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 38 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 38 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 38 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 38 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 38 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 38 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 38 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 38 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 38 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel),
   (forward 38 3 11 (by decide +kernel) (by decide +kernel)).cached 33570824 68719476736 (by decide +kernel),
   (forward 38 1 12 (by decide +kernel) (by decide +kernel)).cached 33562626 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 38) :=
  [(forward 38 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 38 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 38 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 38 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 38 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 38 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 38 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 38 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 38 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel),
   (forward 38 6 10 (by decide +kernel) (by decide +kernel)).cached 67174464 68719476736 (by decide +kernel),
   (forward 38 4 11 (by decide +kernel) (by decide +kernel)).cached 67141648 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 38) :=
  [(forward 38 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 38 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 38 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 38 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 38 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 38 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 38 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 38 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel),
   (forward 38 9 9 (by decide +kernel) (by decide +kernel)).cached 134480384 68719476736 (by decide +kernel),
   (forward 38 7 10 (by decide +kernel) (by decide +kernel)).cached 134348928 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 38) :=
  [(forward 38 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 38 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 38 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 38 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 38 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 38 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 38 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel),
   (forward 38 12 8 (by decide +kernel) (by decide +kernel)).cached 269488128 68719476736 (by decide +kernel),
   (forward 38 10 9 (by decide +kernel) (by decide +kernel)).cached 268960768 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 38) :=
  [(forward 38 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 38 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 38 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 38 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 38 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 38 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel),
   (forward 38 15 7 (by decide +kernel) (by decide +kernel)).cached 541097984 68719476736 (by decide +kernel),
   (forward 38 13 8 (by decide +kernel) (by decide +kernel)).cached 538976256 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 38) :=
  [(forward 38 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 38 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 38 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 38 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 38 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel),
   (forward 38 18 6 (by decide +kernel) (by decide +kernel)).cached 1090781184 68719476736 (by decide +kernel),
   (forward 38 16 7 (by decide +kernel) (by decide +kernel)).cached 1082195968 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 38) :=
  [(forward 38 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 38 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 38 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 38 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel),
   (forward 38 21 5 (by decide +kernel) (by decide +kernel)).cached 2216689664 68719476736 (by decide +kernel),
   (forward 38 19 6 (by decide +kernel) (by decide +kernel)).cached 2181562368 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 38) :=
  [(forward 38 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 38 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 38 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel),
   (forward 38 24 4 (by decide +kernel) (by decide +kernel)).cached 4580179968 68719476736 (by decide +kernel),
   (forward 38 22 5 (by decide +kernel) (by decide +kernel)).cached 4433379328 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 38) :=
  [(forward 38 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 38 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel),
   (forward 38 27 3 (by decide +kernel) (by decide +kernel)).cached 9797894144 68719476736 (by decide +kernel),
   (forward 38 25 4 (by decide +kernel) (by decide +kernel)).cached 9160359936 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 38) :=
  [(forward 38 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel),
   (forward 38 30 2 (by decide +kernel) (by decide +kernel)).cached 22548578304 68719476736 (by decide +kernel),
   (forward 38 28 3 (by decide +kernel) (by decide +kernel)).cached 19595788288 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows35 : List (ForwardCapped.Rule 38) :=
  [(forward 38 33 1 (by decide +kernel) (by decide +kernel)).cached 60129542144 68719476736 (by decide +kernel),
   (forward 38 31 2 (by decide +kernel) (by decide +kernel)).cached 45097156608 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows36 : List (ForwardCapped.Rule 38) :=
  [(forward 38 34 1 (by decide +kernel) (by decide +kernel)).cached 120259084288 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 38) :=
  if point < 38 then (if point < 19 then (if point < 9 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)))) else (if point < 14 then (if point < 11 then (if point < 10 then rows09 else rows10) else (if point < 12 then rows11 else (if point < 13 then rows12 else rows13))) else (if point < 16 then (if point < 15 then rows14 else rows15) else (if point < 17 then rows16 else (if point < 18 then rows17 else rows18))))) else (if point < 28 then (if point < 23 then (if point < 21 then (if point < 20 then rows19 else rows20) else (if point < 22 then rows21 else rows22)) else (if point < 25 then (if point < 24 then rows23 else rows24) else (if point < 26 then rows25 else (if point < 27 then rows26 else rows27)))) else (if point < 33 then (if point < 30 then (if point < 29 then rows28 else rows29) else (if point < 31 then rows30 else (if point < 32 then rows31 else rows32))) else (if point < 35 then (if point < 34 then rows33 else rows34) else (if point < 36 then rows35 else (if point < 37 then rows36 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 38 then (if length < 19 then (if length < 9 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else (if length < 7 then 5 else (if length < 8 then 5 else 6)))) else (if length < 14 then (if length < 11 then (if length < 10 then 7 else 8) else (if length < 12 then 8 else (if length < 13 then 8 else 9))) else (if length < 16 then (if length < 15 then 9 else 10) else (if length < 17 then 10 else 11)))) else (if length < 28 then (if length < 23 then (if length < 21 then 12 else 13) else (if length < 25 then 14 else (if length < 26 then 15 else (if length < 27 then 15 else 16)))) else (if length < 33 then (if length < 30 then 17 else 18) else (if length < 35 then (if length < 34 then 19 else 20) else (if length < 36 then 20 else (if length < 37 then 20 else 21)))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 38).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21] length := by
  by_cases inside : length < 38
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rejected : ForwardCapped.search fastCap rows 38 0 0 0 22 = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 38) : count selection 0 38 ≤ 21 := by
  apply ForwardCapped.upper ForwardCap37.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21] := extend ForwardCap37.all upper_bound

end ForwardCap38
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 39) :=
  [(forward 39 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 39) :=
  [(forward 39 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 39) :=
  [(forward 39 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 39 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 39) :=
  [(forward 39 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 39 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 39) :=
  [(forward 39 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 39 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 39 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 39) :=
  [(forward 39 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 39 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 39 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 39) :=
  [(forward 39 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 39 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 39 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 39 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 39) :=
  [(forward 39 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 39 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 39 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 39 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 39) :=
  [(forward 39 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 39 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 39 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 39 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 39 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 39) :=
  [(forward 39 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 39 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 39 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 39 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 39 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 39) :=
  [(forward 39 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 39 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 39 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 39 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 39 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 39 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 39) :=
  [(forward 39 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 39 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 39 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 39 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 39 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 39 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 39) :=
  [(forward 39 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 39 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 39 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 39 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 39 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 39 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 39 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 39) :=
  [(forward 39 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 39 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 39 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 39 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 39 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 39 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 39 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 39) :=
  [(forward 39 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 39 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 39 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 39 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 39 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 39 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 39 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 39 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 39) :=
  [(forward 39 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 39 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 39 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 39 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 39 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 39 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 39 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 39 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 39) :=
  [(forward 39 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 39 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 39 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 39 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 39 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 39 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 39 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 39 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 39 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 39) :=
  [(forward 39 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 39 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 39 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 39 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 39 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 39 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 39 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 39 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 39 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 39) :=
  [(forward 39 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 39 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 39 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 39 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 39 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 39 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 39 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 39 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 39 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 39 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 39) :=
  [(forward 39 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 39 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 39 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 39 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 39 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 39 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 39 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 39 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 39 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 39 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 39) :=
  [(forward 39 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 39 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 39 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 39 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 39 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 39 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 39 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 39 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 39 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 39 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 39 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 39) :=
  [(forward 39 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 39 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 39 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 39 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 39 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 39 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 39 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 39 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 39 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 39 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 39 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 39) :=
  [(forward 39 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 39 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 39 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 39 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 39 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 39 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 39 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 39 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 39 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 39 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 39 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel),
   (forward 39 0 12 (by decide +kernel) (by decide +kernel)).cached 16781313 68719476736 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 39) :=
  [(forward 39 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 39 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 39 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 39 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 39 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 39 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 39 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 39 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 39 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 39 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel),
   (forward 39 3 11 (by decide +kernel) (by decide +kernel)).cached 33570824 68719476736 (by decide +kernel),
   (forward 39 1 12 (by decide +kernel) (by decide +kernel)).cached 33562626 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 39) :=
  [(forward 39 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 39 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 39 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 39 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 39 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 39 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 39 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 39 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 39 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel),
   (forward 39 6 10 (by decide +kernel) (by decide +kernel)).cached 67174464 68719476736 (by decide +kernel),
   (forward 39 4 11 (by decide +kernel) (by decide +kernel)).cached 67141648 137438953472 (by decide +kernel),
   (forward 39 2 12 (by decide +kernel) (by decide +kernel)).cached 67125252 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 39) :=
  [(forward 39 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 39 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 39 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 39 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 39 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 39 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 39 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 39 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel),
   (forward 39 9 9 (by decide +kernel) (by decide +kernel)).cached 134480384 68719476736 (by decide +kernel),
   (forward 39 7 10 (by decide +kernel) (by decide +kernel)).cached 134348928 137438953472 (by decide +kernel),
   (forward 39 5 11 (by decide +kernel) (by decide +kernel)).cached 134283296 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 39) :=
  [(forward 39 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 39 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 39 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 39 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 39 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 39 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 39 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel),
   (forward 39 12 8 (by decide +kernel) (by decide +kernel)).cached 269488128 68719476736 (by decide +kernel),
   (forward 39 10 9 (by decide +kernel) (by decide +kernel)).cached 268960768 137438953472 (by decide +kernel),
   (forward 39 8 10 (by decide +kernel) (by decide +kernel)).cached 268697856 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 39) :=
  [(forward 39 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 39 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 39 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 39 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 39 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 39 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel),
   (forward 39 15 7 (by decide +kernel) (by decide +kernel)).cached 541097984 68719476736 (by decide +kernel),
   (forward 39 13 8 (by decide +kernel) (by decide +kernel)).cached 538976256 137438953472 (by decide +kernel),
   (forward 39 11 9 (by decide +kernel) (by decide +kernel)).cached 537921536 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 39) :=
  [(forward 39 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 39 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 39 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 39 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 39 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel),
   (forward 39 18 6 (by decide +kernel) (by decide +kernel)).cached 1090781184 68719476736 (by decide +kernel),
   (forward 39 16 7 (by decide +kernel) (by decide +kernel)).cached 1082195968 137438953472 (by decide +kernel),
   (forward 39 14 8 (by decide +kernel) (by decide +kernel)).cached 1077952512 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 39) :=
  [(forward 39 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 39 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 39 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 39 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel),
   (forward 39 21 5 (by decide +kernel) (by decide +kernel)).cached 2216689664 68719476736 (by decide +kernel),
   (forward 39 19 6 (by decide +kernel) (by decide +kernel)).cached 2181562368 137438953472 (by decide +kernel),
   (forward 39 17 7 (by decide +kernel) (by decide +kernel)).cached 2164391936 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 39) :=
  [(forward 39 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 39 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 39 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel),
   (forward 39 24 4 (by decide +kernel) (by decide +kernel)).cached 4580179968 68719476736 (by decide +kernel),
   (forward 39 22 5 (by decide +kernel) (by decide +kernel)).cached 4433379328 137438953472 (by decide +kernel),
   (forward 39 20 6 (by decide +kernel) (by decide +kernel)).cached 4363124736 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 39) :=
  [(forward 39 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 39 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel),
   (forward 39 27 3 (by decide +kernel) (by decide +kernel)).cached 9797894144 68719476736 (by decide +kernel),
   (forward 39 25 4 (by decide +kernel) (by decide +kernel)).cached 9160359936 137438953472 (by decide +kernel),
   (forward 39 23 5 (by decide +kernel) (by decide +kernel)).cached 8866758656 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 39) :=
  [(forward 39 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel),
   (forward 39 30 2 (by decide +kernel) (by decide +kernel)).cached 22548578304 68719476736 (by decide +kernel),
   (forward 39 28 3 (by decide +kernel) (by decide +kernel)).cached 19595788288 137438953472 (by decide +kernel),
   (forward 39 26 4 (by decide +kernel) (by decide +kernel)).cached 18320719872 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows35 : List (ForwardCapped.Rule 39) :=
  [(forward 39 33 1 (by decide +kernel) (by decide +kernel)).cached 60129542144 68719476736 (by decide +kernel),
   (forward 39 31 2 (by decide +kernel) (by decide +kernel)).cached 45097156608 137438953472 (by decide +kernel),
   (forward 39 29 3 (by decide +kernel) (by decide +kernel)).cached 39191576576 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows36 : List (ForwardCapped.Rule 39) :=
  [(forward 39 34 1 (by decide +kernel) (by decide +kernel)).cached 120259084288 137438953472 (by decide +kernel),
   (forward 39 32 2 (by decide +kernel) (by decide +kernel)).cached 90194313216 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows37 : List (ForwardCapped.Rule 39) :=
  [(forward 39 35 1 (by decide +kernel) (by decide +kernel)).cached 240518168576 274877906944 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 39) :=
  if point < 39 then (if point < 19 then (if point < 9 then (if point < 4 then (if point < 2 then [] else (if point < 3 then rows02 else rows03)) else (if point < 6 then (if point < 5 then rows04 else rows05) else (if point < 7 then rows06 else (if point < 8 then rows07 else rows08)))) else (if point < 14 then (if point < 11 then (if point < 10 then rows09 else rows10) else (if point < 12 then rows11 else (if point < 13 then rows12 else rows13))) else (if point < 16 then (if point < 15 then rows14 else rows15) else (if point < 17 then rows16 else (if point < 18 then rows17 else rows18))))) else (if point < 29 then (if point < 24 then (if point < 21 then (if point < 20 then rows19 else rows20) else (if point < 22 then rows21 else (if point < 23 then rows22 else rows23))) else (if point < 26 then (if point < 25 then rows24 else rows25) else (if point < 27 then rows26 else (if point < 28 then rows27 else rows28)))) else (if point < 34 then (if point < 31 then (if point < 30 then rows29 else rows30) else (if point < 32 then rows31 else (if point < 33 then rows32 else rows33))) else (if point < 36 then (if point < 35 then rows34 else rows35) else (if point < 37 then rows36 else (if point < 38 then rows37 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 39 then (if length < 19 then (if length < 9 then (if length < 4 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 6 then (if length < 5 then 3 else 4) else (if length < 7 then 5 else (if length < 8 then 5 else 6)))) else (if length < 14 then (if length < 11 then (if length < 10 then 7 else 8) else (if length < 12 then 8 else (if length < 13 then 8 else 9))) else (if length < 16 then (if length < 15 then 9 else 10) else (if length < 17 then 10 else 11)))) else (if length < 29 then (if length < 24 then (if length < 21 then 12 else (if length < 22 then 13 else (if length < 23 then 13 else 14))) else (if length < 26 then (if length < 25 then 14 else 15) else (if length < 27 then 15 else (if length < 28 then 16 else 17)))) else (if length < 34 then (if length < 31 then (if length < 30 then 17 else 18) else (if length < 32 then 18 else (if length < 33 then 18 else 19))) else (if length < 36 then 20 else (if length < 37 then 20 else 21))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 39).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21] length := by
  by_cases inside : length < 39
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

end ForwardCap39
end FourTermInterval.Capped

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf000 : ForwardCapped.search fastCap rows 35 4 5 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf001 : ForwardCapped.search fastCap rows 35 4 13 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf002 : ForwardCapped.search fastCap rows 35 4 3 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf003 : ForwardCapped.search fastCap rows 34 5 11 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf004 : ForwardCapped.search fastCap rows 33 6 27 0 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf005 : ForwardCapped.search fastCap rows 33 6 59 192 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf006 : ForwardCapped.search fastCap rows 34 5 7 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf007 : ForwardCapped.search fastCap rows 33 6 23 72 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf008 : ForwardCapped.search fastCap rows 31 8 55 72 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf009 : ForwardCapped.search fastCap rows 30 9 183 1096 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf010 : ForwardCapped.search fastCap rows 30 9 439 7240 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped.ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0000 : ForwardCapped.search fastCap rows 38 1 0 0 22 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0001 : ForwardCapped.search fastCap rows 36 3 1 0 21 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0002 : ForwardCapped.search fastCap rows 36 3 5 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 3) (prior := 5) (banned := 0) (need := 19) rejectedLeaf000 rejectedLeaf001

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0003 : ForwardCapped.search fastCap rows 37 2 1 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 2) (prior := 1) (banned := 0) (need := 20) branch0001 branch0002

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0004 : ForwardCapped.search fastCap rows 34 5 27 0 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 5) (prior := 27) (banned := 0) (need := 17) rejectedLeaf004 rejectedLeaf005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0005 : ForwardCapped.search fastCap rows 35 4 11 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 4) (prior := 11) (banned := 0) (need := 18) rejectedLeaf003 branch0004

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0006 : ForwardCapped.search fastCap rows 36 3 3 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 3) (prior := 3) (banned := 0) (need := 19) rejectedLeaf002 branch0005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0007 : ForwardCapped.search fastCap rows 31 8 183 1096 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 30) (point := 8) (prior := 183) (banned := 1096) (need := 15) rejectedLeaf009 rejectedLeaf010

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0008 : ForwardCapped.search fastCap rows 32 7 55 72 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 31) (point := 7) (prior := 55) (banned := 72) (need := 16) rejectedLeaf008 branch0007

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0009 : ForwardCapped.search fastCap rows 33 6 55 72 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 6) (prior := 55) (banned := 72) (need := 16) (by decide +kernel) branch0008

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0010 : ForwardCapped.search fastCap rows 34 5 23 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 5) (prior := 23) (banned := 72) (need := 17) rejectedLeaf007 branch0009

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0011 : ForwardCapped.search fastCap rows 35 4 7 8 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 4) (prior := 7) (banned := 8) (need := 18) rejectedLeaf006 branch0010

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0012 : ForwardCapped.search fastCap rows 36 3 7 8 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 3) (prior := 7) (banned := 8) (need := 18) (by decide +kernel) branch0011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0013 : ForwardCapped.search fastCap rows 37 2 3 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 2) (prior := 3) (banned := 0) (need := 19) branch0006 branch0012

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0014 : ForwardCapped.search fastCap rows 38 1 1 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 1) (prior := 1) (banned := 0) (need := 20) branch0003 branch0013

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0015 : ForwardCapped.search fastCap rows 39 0 0 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 0) (prior := 0) (banned := 0) (need := 21) branch0000 branch0014

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejected : ForwardCapped.search fastCap rows 39 0 0 0 22 = false := branch0015

end FourTermInterval.Capped.ForwardCap39

namespace FourTermInterval.Capped

namespace ForwardCap39

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 39) : count selection 0 39 ≤ 21 := by
  apply ForwardCapped.upper ForwardCap38.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21] := extend ForwardCap38.all upper_bound

end ForwardCap39
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap40

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 40) : count selection 0 40 ≤ 22 :=
  next ForwardCap39.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22] := extend ForwardCap39.all upper_bound

end ForwardCap40
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 41) :=
  [(forward 41 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 41) :=
  [(forward 41 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 41) :=
  [(forward 41 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 41 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 41) :=
  [(forward 41 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 41 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 41) :=
  [(forward 41 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 41 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 41 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 41) :=
  [(forward 41 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 41 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 41 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 41) :=
  [(forward 41 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 41 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 41 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 41 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 41) :=
  [(forward 41 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 41 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 41 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 41 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 41) :=
  [(forward 41 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 41 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 41 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 41 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 41 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 41) :=
  [(forward 41 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 41 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 41 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 41 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 41 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 41) :=
  [(forward 41 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 41 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 41 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 41 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 41 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 41 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 41) :=
  [(forward 41 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 41 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 41 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 41 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 41 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 41 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 41) :=
  [(forward 41 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 41 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 41 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 41 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 41 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 41 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 41 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 41) :=
  [(forward 41 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 41 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 41 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 41 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 41 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 41 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 41 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 41) :=
  [(forward 41 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 41 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 41 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 41 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 41 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 41 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 41 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 41 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 41) :=
  [(forward 41 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 41 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 41 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 41 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 41 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 41 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 41 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 41 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 41) :=
  [(forward 41 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 41 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 41 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 41 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 41 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 41 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 41 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 41 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 41 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 41) :=
  [(forward 41 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 41 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 41 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 41 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 41 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 41 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 41 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 41 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 41 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 41) :=
  [(forward 41 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 41 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 41 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 41 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 41 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 41 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 41 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 41 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 41 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 41 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 41) :=
  [(forward 41 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 41 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 41 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 41 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 41 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 41 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 41 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 41 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 41 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 41 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 41) :=
  [(forward 41 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 41 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 41 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 41 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 41 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 41 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 41 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 41 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 41 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 41 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 41 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 41) :=
  [(forward 41 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 41 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 41 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 41 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 41 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 41 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 41 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 41 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 41 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 41 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 41 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 41) :=
  [(forward 41 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 41 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 41 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 41 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 41 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 41 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 41 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 41 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 41 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 41 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 41 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel),
   (forward 41 0 12 (by decide +kernel) (by decide +kernel)).cached 16781313 68719476736 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 41) :=
  [(forward 41 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 41 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 41 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 41 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 41 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 41 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 41 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 41 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 41 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 41 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel),
   (forward 41 3 11 (by decide +kernel) (by decide +kernel)).cached 33570824 68719476736 (by decide +kernel),
   (forward 41 1 12 (by decide +kernel) (by decide +kernel)).cached 33562626 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 41) :=
  [(forward 41 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 41 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 41 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 41 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 41 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 41 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 41 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 41 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 41 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel),
   (forward 41 6 10 (by decide +kernel) (by decide +kernel)).cached 67174464 68719476736 (by decide +kernel),
   (forward 41 4 11 (by decide +kernel) (by decide +kernel)).cached 67141648 137438953472 (by decide +kernel),
   (forward 41 2 12 (by decide +kernel) (by decide +kernel)).cached 67125252 274877906944 (by decide +kernel),
   (forward 41 0 13 (by decide +kernel) (by decide +kernel)).cached 67117057 549755813888 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 41) :=
  [(forward 41 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 41 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 41 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 41 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 41 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 41 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 41 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 41 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel),
   (forward 41 9 9 (by decide +kernel) (by decide +kernel)).cached 134480384 68719476736 (by decide +kernel),
   (forward 41 7 10 (by decide +kernel) (by decide +kernel)).cached 134348928 137438953472 (by decide +kernel),
   (forward 41 5 11 (by decide +kernel) (by decide +kernel)).cached 134283296 274877906944 (by decide +kernel),
   (forward 41 3 12 (by decide +kernel) (by decide +kernel)).cached 134250504 549755813888 (by decide +kernel),
   (forward 41 1 13 (by decide +kernel) (by decide +kernel)).cached 134234114 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 41) :=
  [(forward 41 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 41 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 41 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 41 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 41 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 41 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 41 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel),
   (forward 41 12 8 (by decide +kernel) (by decide +kernel)).cached 269488128 68719476736 (by decide +kernel),
   (forward 41 10 9 (by decide +kernel) (by decide +kernel)).cached 268960768 137438953472 (by decide +kernel),
   (forward 41 8 10 (by decide +kernel) (by decide +kernel)).cached 268697856 274877906944 (by decide +kernel),
   (forward 41 6 11 (by decide +kernel) (by decide +kernel)).cached 268566592 549755813888 (by decide +kernel),
   (forward 41 4 12 (by decide +kernel) (by decide +kernel)).cached 268501008 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 41) :=
  [(forward 41 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 41 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 41 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 41 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 41 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 41 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel),
   (forward 41 15 7 (by decide +kernel) (by decide +kernel)).cached 541097984 68719476736 (by decide +kernel),
   (forward 41 13 8 (by decide +kernel) (by decide +kernel)).cached 538976256 137438953472 (by decide +kernel),
   (forward 41 11 9 (by decide +kernel) (by decide +kernel)).cached 537921536 274877906944 (by decide +kernel),
   (forward 41 9 10 (by decide +kernel) (by decide +kernel)).cached 537395712 549755813888 (by decide +kernel),
   (forward 41 7 11 (by decide +kernel) (by decide +kernel)).cached 537133184 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 41) :=
  [(forward 41 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 41 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 41 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 41 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 41 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel),
   (forward 41 18 6 (by decide +kernel) (by decide +kernel)).cached 1090781184 68719476736 (by decide +kernel),
   (forward 41 16 7 (by decide +kernel) (by decide +kernel)).cached 1082195968 137438953472 (by decide +kernel),
   (forward 41 14 8 (by decide +kernel) (by decide +kernel)).cached 1077952512 274877906944 (by decide +kernel),
   (forward 41 12 9 (by decide +kernel) (by decide +kernel)).cached 1075843072 549755813888 (by decide +kernel),
   (forward 41 10 10 (by decide +kernel) (by decide +kernel)).cached 1074791424 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 41) :=
  [(forward 41 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 41 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 41 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 41 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel),
   (forward 41 21 5 (by decide +kernel) (by decide +kernel)).cached 2216689664 68719476736 (by decide +kernel),
   (forward 41 19 6 (by decide +kernel) (by decide +kernel)).cached 2181562368 137438953472 (by decide +kernel),
   (forward 41 17 7 (by decide +kernel) (by decide +kernel)).cached 2164391936 274877906944 (by decide +kernel),
   (forward 41 15 8 (by decide +kernel) (by decide +kernel)).cached 2155905024 549755813888 (by decide +kernel),
   (forward 41 13 9 (by decide +kernel) (by decide +kernel)).cached 2151686144 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 41) :=
  [(forward 41 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 41 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 41 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel),
   (forward 41 24 4 (by decide +kernel) (by decide +kernel)).cached 4580179968 68719476736 (by decide +kernel),
   (forward 41 22 5 (by decide +kernel) (by decide +kernel)).cached 4433379328 137438953472 (by decide +kernel),
   (forward 41 20 6 (by decide +kernel) (by decide +kernel)).cached 4363124736 274877906944 (by decide +kernel),
   (forward 41 18 7 (by decide +kernel) (by decide +kernel)).cached 4328783872 549755813888 (by decide +kernel),
   (forward 41 16 8 (by decide +kernel) (by decide +kernel)).cached 4311810048 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 41) :=
  [(forward 41 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 41 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel),
   (forward 41 27 3 (by decide +kernel) (by decide +kernel)).cached 9797894144 68719476736 (by decide +kernel),
   (forward 41 25 4 (by decide +kernel) (by decide +kernel)).cached 9160359936 137438953472 (by decide +kernel),
   (forward 41 23 5 (by decide +kernel) (by decide +kernel)).cached 8866758656 274877906944 (by decide +kernel),
   (forward 41 21 6 (by decide +kernel) (by decide +kernel)).cached 8726249472 549755813888 (by decide +kernel),
   (forward 41 19 7 (by decide +kernel) (by decide +kernel)).cached 8657567744 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 41) :=
  [(forward 41 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel),
   (forward 41 30 2 (by decide +kernel) (by decide +kernel)).cached 22548578304 68719476736 (by decide +kernel),
   (forward 41 28 3 (by decide +kernel) (by decide +kernel)).cached 19595788288 137438953472 (by decide +kernel),
   (forward 41 26 4 (by decide +kernel) (by decide +kernel)).cached 18320719872 274877906944 (by decide +kernel),
   (forward 41 24 5 (by decide +kernel) (by decide +kernel)).cached 17733517312 549755813888 (by decide +kernel),
   (forward 41 22 6 (by decide +kernel) (by decide +kernel)).cached 17452498944 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows35 : List (ForwardCapped.Rule 41) :=
  [(forward 41 33 1 (by decide +kernel) (by decide +kernel)).cached 60129542144 68719476736 (by decide +kernel),
   (forward 41 31 2 (by decide +kernel) (by decide +kernel)).cached 45097156608 137438953472 (by decide +kernel),
   (forward 41 29 3 (by decide +kernel) (by decide +kernel)).cached 39191576576 274877906944 (by decide +kernel),
   (forward 41 27 4 (by decide +kernel) (by decide +kernel)).cached 36641439744 549755813888 (by decide +kernel),
   (forward 41 25 5 (by decide +kernel) (by decide +kernel)).cached 35467034624 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows36 : List (ForwardCapped.Rule 41) :=
  [(forward 41 34 1 (by decide +kernel) (by decide +kernel)).cached 120259084288 137438953472 (by decide +kernel),
   (forward 41 32 2 (by decide +kernel) (by decide +kernel)).cached 90194313216 274877906944 (by decide +kernel),
   (forward 41 30 3 (by decide +kernel) (by decide +kernel)).cached 78383153152 549755813888 (by decide +kernel),
   (forward 41 28 4 (by decide +kernel) (by decide +kernel)).cached 73282879488 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows37 : List (ForwardCapped.Rule 41) :=
  [(forward 41 35 1 (by decide +kernel) (by decide +kernel)).cached 240518168576 274877906944 (by decide +kernel),
   (forward 41 33 2 (by decide +kernel) (by decide +kernel)).cached 180388626432 549755813888 (by decide +kernel),
   (forward 41 31 3 (by decide +kernel) (by decide +kernel)).cached 156766306304 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows38 : List (ForwardCapped.Rule 41) :=
  [(forward 41 36 1 (by decide +kernel) (by decide +kernel)).cached 481036337152 549755813888 (by decide +kernel),
   (forward 41 34 2 (by decide +kernel) (by decide +kernel)).cached 360777252864 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows39 : List (ForwardCapped.Rule 41) :=
  [(forward 41 37 1 (by decide +kernel) (by decide +kernel)).cached 962072674304 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 41) :=
  if point < 41 then (if point < 20 then (if point < 10 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 7 then (if point < 6 then rows05 else rows06) else (if point < 8 then rows07 else (if point < 9 then rows08 else rows09)))) else (if point < 15 then (if point < 12 then (if point < 11 then rows10 else rows11) else (if point < 13 then rows12 else (if point < 14 then rows13 else rows14))) else (if point < 17 then (if point < 16 then rows15 else rows16) else (if point < 18 then rows17 else (if point < 19 then rows18 else rows19))))) else (if point < 30 then (if point < 25 then (if point < 22 then (if point < 21 then rows20 else rows21) else (if point < 23 then rows22 else (if point < 24 then rows23 else rows24))) else (if point < 27 then (if point < 26 then rows25 else rows26) else (if point < 28 then rows27 else (if point < 29 then rows28 else rows29)))) else (if point < 35 then (if point < 32 then (if point < 31 then rows30 else rows31) else (if point < 33 then rows32 else (if point < 34 then rows33 else rows34))) else (if point < 38 then (if point < 36 then rows35 else (if point < 37 then rows36 else rows37)) else (if point < 39 then rows38 else (if point < 40 then rows39 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 41 then (if length < 20 then (if length < 10 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 7 then (if length < 6 then 4 else 5) else (if length < 8 then 5 else (if length < 9 then 6 else 7)))) else (if length < 15 then (if length < 12 then 8 else (if length < 13 then 8 else 9)) else (if length < 17 then 10 else (if length < 18 then 11 else (if length < 19 then 11 else 12))))) else (if length < 30 then (if length < 25 then (if length < 22 then (if length < 21 then 12 else 13) else (if length < 23 then 13 else 14)) else (if length < 27 then 15 else (if length < 28 then 16 else 17))) else (if length < 35 then (if length < 32 then 18 else (if length < 33 then 18 else (if length < 34 then 19 else 20))) else (if length < 38 then (if length < 36 then 20 else (if length < 37 then 20 else 21)) else (if length < 39 then 21 else (if length < 40 then 21 else 22)))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 41).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22] length := by
  by_cases inside : length < 41
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

end ForwardCap41
end FourTermInterval.Capped

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf000 : ForwardCapped.search fastCap rows 37 4 3 0 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf001 : ForwardCapped.search fastCap rows 36 5 11 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf002 : ForwardCapped.search fastCap rows 35 6 27 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf003 : ForwardCapped.search fastCap rows 35 6 59 192 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf004 : ForwardCapped.search fastCap rows 36 5 7 8 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf005 : ForwardCapped.search fastCap rows 35 6 23 72 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf006 : ForwardCapped.search fastCap rows 33 8 55 72 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf007 : ForwardCapped.search fastCap rows 32 9 183 1096 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf008 : ForwardCapped.search fastCap rows 32 9 439 7240 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped.ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0000 : ForwardCapped.search fastCap rows 40 1 0 0 23 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0001 : ForwardCapped.search fastCap rows 39 2 1 0 22 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0002 : ForwardCapped.search fastCap rows 36 5 27 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 5) (prior := 27) (banned := 0) (need := 18) rejectedLeaf002 rejectedLeaf003

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0003 : ForwardCapped.search fastCap rows 37 4 11 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 4) (prior := 11) (banned := 0) (need := 19) rejectedLeaf001 branch0002

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0004 : ForwardCapped.search fastCap rows 38 3 3 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 3) (prior := 3) (banned := 0) (need := 20) rejectedLeaf000 branch0003

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0005 : ForwardCapped.search fastCap rows 33 8 183 1096 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 8) (prior := 183) (banned := 1096) (need := 16) rejectedLeaf007 rejectedLeaf008

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0006 : ForwardCapped.search fastCap rows 34 7 55 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 7) (prior := 55) (banned := 72) (need := 17) rejectedLeaf006 branch0005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0007 : ForwardCapped.search fastCap rows 35 6 55 72 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 6) (prior := 55) (banned := 72) (need := 17) (by decide +kernel) branch0006

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0008 : ForwardCapped.search fastCap rows 36 5 23 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 5) (prior := 23) (banned := 72) (need := 18) rejectedLeaf005 branch0007

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0009 : ForwardCapped.search fastCap rows 37 4 7 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 4) (prior := 7) (banned := 8) (need := 19) rejectedLeaf004 branch0008

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0010 : ForwardCapped.search fastCap rows 38 3 7 8 20 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 37) (point := 3) (prior := 7) (banned := 8) (need := 19) (by decide +kernel) branch0009

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0011 : ForwardCapped.search fastCap rows 39 2 3 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 2) (prior := 3) (banned := 0) (need := 20) branch0004 branch0010

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0012 : ForwardCapped.search fastCap rows 40 1 1 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 1) (prior := 1) (banned := 0) (need := 21) branch0001 branch0011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0013 : ForwardCapped.search fastCap rows 41 0 0 0 23 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 40) (point := 0) (prior := 0) (banned := 0) (need := 22) branch0000 branch0012

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejected : ForwardCapped.search fastCap rows 41 0 0 0 23 = false := branch0013

end FourTermInterval.Capped.ForwardCap41

namespace FourTermInterval.Capped

namespace ForwardCap41

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 41) : count selection 0 41 ≤ 22 := by
  apply ForwardCapped.upper ForwardCap40.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22] := extend ForwardCap40.all upper_bound

end ForwardCap41
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 42) :=
  [(forward 42 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 42) :=
  [(forward 42 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 42) :=
  [(forward 42 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 42 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 42) :=
  [(forward 42 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 42 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 42) :=
  [(forward 42 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 42 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 42 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 42) :=
  [(forward 42 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 42 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 42 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 42) :=
  [(forward 42 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 42 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 42 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 42 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 42) :=
  [(forward 42 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 42 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 42 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 42 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 42) :=
  [(forward 42 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 42 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 42 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 42 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 42 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 42) :=
  [(forward 42 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 42 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 42 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 42 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 42 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 42) :=
  [(forward 42 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 42 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 42 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 42 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 42 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 42 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 42) :=
  [(forward 42 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 42 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 42 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 42 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 42 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 42 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 42) :=
  [(forward 42 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 42 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 42 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 42 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 42 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 42 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 42 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 42) :=
  [(forward 42 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 42 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 42 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 42 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 42 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 42 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 42 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 42) :=
  [(forward 42 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 42 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 42 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 42 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 42 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 42 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 42 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 42 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 42) :=
  [(forward 42 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 42 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 42 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 42 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 42 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 42 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 42 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 42 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 42) :=
  [(forward 42 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 42 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 42 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 42 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 42 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 42 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 42 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 42 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 42 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 42) :=
  [(forward 42 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 42 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 42 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 42 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 42 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 42 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 42 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 42 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 42 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 42) :=
  [(forward 42 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 42 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 42 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 42 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 42 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 42 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 42 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 42 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 42 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 42 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 42) :=
  [(forward 42 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 42 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 42 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 42 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 42 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 42 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 42 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 42 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 42 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 42 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 42) :=
  [(forward 42 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 42 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 42 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 42 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 42 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 42 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 42 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 42 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 42 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 42 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 42 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 42) :=
  [(forward 42 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 42 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 42 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 42 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 42 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 42 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 42 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 42 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 42 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 42 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 42 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 42) :=
  [(forward 42 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 42 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 42 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 42 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 42 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 42 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 42 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 42 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 42 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 42 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 42 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel),
   (forward 42 0 12 (by decide +kernel) (by decide +kernel)).cached 16781313 68719476736 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 42) :=
  [(forward 42 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 42 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 42 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 42 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 42 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 42 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 42 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 42 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 42 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 42 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel),
   (forward 42 3 11 (by decide +kernel) (by decide +kernel)).cached 33570824 68719476736 (by decide +kernel),
   (forward 42 1 12 (by decide +kernel) (by decide +kernel)).cached 33562626 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 42) :=
  [(forward 42 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 42 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 42 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 42 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 42 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 42 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 42 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 42 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 42 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel),
   (forward 42 6 10 (by decide +kernel) (by decide +kernel)).cached 67174464 68719476736 (by decide +kernel),
   (forward 42 4 11 (by decide +kernel) (by decide +kernel)).cached 67141648 137438953472 (by decide +kernel),
   (forward 42 2 12 (by decide +kernel) (by decide +kernel)).cached 67125252 274877906944 (by decide +kernel),
   (forward 42 0 13 (by decide +kernel) (by decide +kernel)).cached 67117057 549755813888 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 42) :=
  [(forward 42 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 42 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 42 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 42 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 42 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 42 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 42 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 42 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel),
   (forward 42 9 9 (by decide +kernel) (by decide +kernel)).cached 134480384 68719476736 (by decide +kernel),
   (forward 42 7 10 (by decide +kernel) (by decide +kernel)).cached 134348928 137438953472 (by decide +kernel),
   (forward 42 5 11 (by decide +kernel) (by decide +kernel)).cached 134283296 274877906944 (by decide +kernel),
   (forward 42 3 12 (by decide +kernel) (by decide +kernel)).cached 134250504 549755813888 (by decide +kernel),
   (forward 42 1 13 (by decide +kernel) (by decide +kernel)).cached 134234114 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 42) :=
  [(forward 42 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 42 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 42 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 42 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 42 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 42 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 42 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel),
   (forward 42 12 8 (by decide +kernel) (by decide +kernel)).cached 269488128 68719476736 (by decide +kernel),
   (forward 42 10 9 (by decide +kernel) (by decide +kernel)).cached 268960768 137438953472 (by decide +kernel),
   (forward 42 8 10 (by decide +kernel) (by decide +kernel)).cached 268697856 274877906944 (by decide +kernel),
   (forward 42 6 11 (by decide +kernel) (by decide +kernel)).cached 268566592 549755813888 (by decide +kernel),
   (forward 42 4 12 (by decide +kernel) (by decide +kernel)).cached 268501008 1099511627776 (by decide +kernel),
   (forward 42 2 13 (by decide +kernel) (by decide +kernel)).cached 268468228 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 42) :=
  [(forward 42 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 42 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 42 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 42 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 42 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 42 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel),
   (forward 42 15 7 (by decide +kernel) (by decide +kernel)).cached 541097984 68719476736 (by decide +kernel),
   (forward 42 13 8 (by decide +kernel) (by decide +kernel)).cached 538976256 137438953472 (by decide +kernel),
   (forward 42 11 9 (by decide +kernel) (by decide +kernel)).cached 537921536 274877906944 (by decide +kernel),
   (forward 42 9 10 (by decide +kernel) (by decide +kernel)).cached 537395712 549755813888 (by decide +kernel),
   (forward 42 7 11 (by decide +kernel) (by decide +kernel)).cached 537133184 1099511627776 (by decide +kernel),
   (forward 42 5 12 (by decide +kernel) (by decide +kernel)).cached 537002016 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 42) :=
  [(forward 42 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 42 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 42 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 42 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 42 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel),
   (forward 42 18 6 (by decide +kernel) (by decide +kernel)).cached 1090781184 68719476736 (by decide +kernel),
   (forward 42 16 7 (by decide +kernel) (by decide +kernel)).cached 1082195968 137438953472 (by decide +kernel),
   (forward 42 14 8 (by decide +kernel) (by decide +kernel)).cached 1077952512 274877906944 (by decide +kernel),
   (forward 42 12 9 (by decide +kernel) (by decide +kernel)).cached 1075843072 549755813888 (by decide +kernel),
   (forward 42 10 10 (by decide +kernel) (by decide +kernel)).cached 1074791424 1099511627776 (by decide +kernel),
   (forward 42 8 11 (by decide +kernel) (by decide +kernel)).cached 1074266368 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 42) :=
  [(forward 42 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 42 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 42 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 42 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel),
   (forward 42 21 5 (by decide +kernel) (by decide +kernel)).cached 2216689664 68719476736 (by decide +kernel),
   (forward 42 19 6 (by decide +kernel) (by decide +kernel)).cached 2181562368 137438953472 (by decide +kernel),
   (forward 42 17 7 (by decide +kernel) (by decide +kernel)).cached 2164391936 274877906944 (by decide +kernel),
   (forward 42 15 8 (by decide +kernel) (by decide +kernel)).cached 2155905024 549755813888 (by decide +kernel),
   (forward 42 13 9 (by decide +kernel) (by decide +kernel)).cached 2151686144 1099511627776 (by decide +kernel),
   (forward 42 11 10 (by decide +kernel) (by decide +kernel)).cached 2149582848 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 42) :=
  [(forward 42 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 42 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 42 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel),
   (forward 42 24 4 (by decide +kernel) (by decide +kernel)).cached 4580179968 68719476736 (by decide +kernel),
   (forward 42 22 5 (by decide +kernel) (by decide +kernel)).cached 4433379328 137438953472 (by decide +kernel),
   (forward 42 20 6 (by decide +kernel) (by decide +kernel)).cached 4363124736 274877906944 (by decide +kernel),
   (forward 42 18 7 (by decide +kernel) (by decide +kernel)).cached 4328783872 549755813888 (by decide +kernel),
   (forward 42 16 8 (by decide +kernel) (by decide +kernel)).cached 4311810048 1099511627776 (by decide +kernel),
   (forward 42 14 9 (by decide +kernel) (by decide +kernel)).cached 4303372288 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 42) :=
  [(forward 42 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 42 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel),
   (forward 42 27 3 (by decide +kernel) (by decide +kernel)).cached 9797894144 68719476736 (by decide +kernel),
   (forward 42 25 4 (by decide +kernel) (by decide +kernel)).cached 9160359936 137438953472 (by decide +kernel),
   (forward 42 23 5 (by decide +kernel) (by decide +kernel)).cached 8866758656 274877906944 (by decide +kernel),
   (forward 42 21 6 (by decide +kernel) (by decide +kernel)).cached 8726249472 549755813888 (by decide +kernel),
   (forward 42 19 7 (by decide +kernel) (by decide +kernel)).cached 8657567744 1099511627776 (by decide +kernel),
   (forward 42 17 8 (by decide +kernel) (by decide +kernel)).cached 8623620096 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 42) :=
  [(forward 42 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel),
   (forward 42 30 2 (by decide +kernel) (by decide +kernel)).cached 22548578304 68719476736 (by decide +kernel),
   (forward 42 28 3 (by decide +kernel) (by decide +kernel)).cached 19595788288 137438953472 (by decide +kernel),
   (forward 42 26 4 (by decide +kernel) (by decide +kernel)).cached 18320719872 274877906944 (by decide +kernel),
   (forward 42 24 5 (by decide +kernel) (by decide +kernel)).cached 17733517312 549755813888 (by decide +kernel),
   (forward 42 22 6 (by decide +kernel) (by decide +kernel)).cached 17452498944 1099511627776 (by decide +kernel),
   (forward 42 20 7 (by decide +kernel) (by decide +kernel)).cached 17315135488 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows35 : List (ForwardCapped.Rule 42) :=
  [(forward 42 33 1 (by decide +kernel) (by decide +kernel)).cached 60129542144 68719476736 (by decide +kernel),
   (forward 42 31 2 (by decide +kernel) (by decide +kernel)).cached 45097156608 137438953472 (by decide +kernel),
   (forward 42 29 3 (by decide +kernel) (by decide +kernel)).cached 39191576576 274877906944 (by decide +kernel),
   (forward 42 27 4 (by decide +kernel) (by decide +kernel)).cached 36641439744 549755813888 (by decide +kernel),
   (forward 42 25 5 (by decide +kernel) (by decide +kernel)).cached 35467034624 1099511627776 (by decide +kernel),
   (forward 42 23 6 (by decide +kernel) (by decide +kernel)).cached 34904997888 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows36 : List (ForwardCapped.Rule 42) :=
  [(forward 42 34 1 (by decide +kernel) (by decide +kernel)).cached 120259084288 137438953472 (by decide +kernel),
   (forward 42 32 2 (by decide +kernel) (by decide +kernel)).cached 90194313216 274877906944 (by decide +kernel),
   (forward 42 30 3 (by decide +kernel) (by decide +kernel)).cached 78383153152 549755813888 (by decide +kernel),
   (forward 42 28 4 (by decide +kernel) (by decide +kernel)).cached 73282879488 1099511627776 (by decide +kernel),
   (forward 42 26 5 (by decide +kernel) (by decide +kernel)).cached 70934069248 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows37 : List (ForwardCapped.Rule 42) :=
  [(forward 42 35 1 (by decide +kernel) (by decide +kernel)).cached 240518168576 274877906944 (by decide +kernel),
   (forward 42 33 2 (by decide +kernel) (by decide +kernel)).cached 180388626432 549755813888 (by decide +kernel),
   (forward 42 31 3 (by decide +kernel) (by decide +kernel)).cached 156766306304 1099511627776 (by decide +kernel),
   (forward 42 29 4 (by decide +kernel) (by decide +kernel)).cached 146565758976 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows38 : List (ForwardCapped.Rule 42) :=
  [(forward 42 36 1 (by decide +kernel) (by decide +kernel)).cached 481036337152 549755813888 (by decide +kernel),
   (forward 42 34 2 (by decide +kernel) (by decide +kernel)).cached 360777252864 1099511627776 (by decide +kernel),
   (forward 42 32 3 (by decide +kernel) (by decide +kernel)).cached 313532612608 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows39 : List (ForwardCapped.Rule 42) :=
  [(forward 42 37 1 (by decide +kernel) (by decide +kernel)).cached 962072674304 1099511627776 (by decide +kernel),
   (forward 42 35 2 (by decide +kernel) (by decide +kernel)).cached 721554505728 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows40 : List (ForwardCapped.Rule 42) :=
  [(forward 42 38 1 (by decide +kernel) (by decide +kernel)).cached 1924145348608 2199023255552 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 42) :=
  if point < 42 then (if point < 21 then (if point < 10 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 7 then (if point < 6 then rows05 else rows06) else (if point < 8 then rows07 else (if point < 9 then rows08 else rows09)))) else (if point < 15 then (if point < 12 then (if point < 11 then rows10 else rows11) else (if point < 13 then rows12 else (if point < 14 then rows13 else rows14))) else (if point < 18 then (if point < 16 then rows15 else (if point < 17 then rows16 else rows17)) else (if point < 19 then rows18 else (if point < 20 then rows19 else rows20))))) else (if point < 31 then (if point < 26 then (if point < 23 then (if point < 22 then rows21 else rows22) else (if point < 24 then rows23 else (if point < 25 then rows24 else rows25))) else (if point < 28 then (if point < 27 then rows26 else rows27) else (if point < 29 then rows28 else (if point < 30 then rows29 else rows30)))) else (if point < 36 then (if point < 33 then (if point < 32 then rows31 else rows32) else (if point < 34 then rows33 else (if point < 35 then rows34 else rows35))) else (if point < 39 then (if point < 37 then rows36 else (if point < 38 then rows37 else rows38)) else (if point < 40 then rows39 else (if point < 41 then rows40 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 42 then (if length < 21 then (if length < 10 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 7 then (if length < 6 then 4 else 5) else (if length < 8 then 5 else (if length < 9 then 6 else 7)))) else (if length < 15 then (if length < 12 then 8 else (if length < 13 then 8 else 9)) else (if length < 18 then (if length < 16 then 10 else (if length < 17 then 10 else 11)) else (if length < 19 then 11 else 12)))) else (if length < 31 then (if length < 26 then (if length < 23 then 13 else (if length < 24 then 14 else (if length < 25 then 14 else 15))) else (if length < 28 then (if length < 27 then 15 else 16) else (if length < 29 then 17 else (if length < 30 then 17 else 18)))) else (if length < 36 then (if length < 33 then 18 else (if length < 34 then 19 else 20)) else (if length < 39 then (if length < 37 then 20 else 21) else (if length < 40 then 21 else 22))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 42).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22] length := by
  by_cases inside : length < 42
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

end ForwardCap42
end FourTermInterval.Capped

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf000 : ForwardCapped.search fastCap rows 37 5 5 0 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf001 : ForwardCapped.search fastCap rows 36 6 21 64 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf002 : ForwardCapped.search fastCap rows 36 6 53 64 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf003 : ForwardCapped.search fastCap rows 35 7 13 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf004 : ForwardCapped.search fastCap rows 35 7 77 512 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf005 : ForwardCapped.search fastCap rows 35 7 45 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf006 : ForwardCapped.search fastCap rows 34 8 109 512 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf007 : ForwardCapped.search fastCap rows 31 11 237 768 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf008 : ForwardCapped.search fastCap rows 31 11 1261 49920 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf009 : ForwardCapped.search fastCap rows 34 8 29 96 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf010 : ForwardCapped.search fastCap rows 33 9 157 96 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf011 : ForwardCapped.search fastCap rows 33 9 413 4192 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf012 : ForwardCapped.search fastCap rows 37 5 3 0 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf013 : ForwardCapped.search fastCap rows 36 6 19 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf014 : ForwardCapped.search fastCap rows 35 7 51 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf015 : ForwardCapped.search fastCap rows 33 9 115 128 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf016 : ForwardCapped.search fastCap rows 33 9 371 5248 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf017 : ForwardCapped.search fastCap rows 35 7 11 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf018 : ForwardCapped.search fastCap rows 35 7 75 512 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf019 : ForwardCapped.search fastCap rows 35 7 43 128 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf020 : ForwardCapped.search fastCap rows 33 9 107 640 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf021 : ForwardCapped.search fastCap rows 33 9 363 640 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf022 : ForwardCapped.search fastCap rows 34 8 27 0 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf023 : ForwardCapped.search fastCap rows 34 8 155 1024 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf024 : ForwardCapped.search fastCap rows 31 11 91 512 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf025 : ForwardCapped.search fastCap rows 31 11 1115 512 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf026 : ForwardCapped.search fastCap rows 33 9 347 5632 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf027 : ForwardCapped.search fastCap rows 33 9 219 1536 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf028 : ForwardCapped.search fastCap rows 30 12 475 5632 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf029 : ForwardCapped.search fastCap rows 30 12 2523 103936 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf030 : ForwardCapped.search fastCap rows 32 10 59 192 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf031 : ForwardCapped.search fastCap rows 32 10 571 8384 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf032 : ForwardCapped.search fastCap rows 32 10 315 4288 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf033 : ForwardCapped.search fastCap rows 32 10 827 12480 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf034 : ForwardCapped.search fastCap rows 35 7 7 8 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf035 : ForwardCapped.search fastCap rows 34 8 71 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf036 : ForwardCapped.search fastCap rows 34 8 199 8 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf037 : ForwardCapped.search fastCap rows 35 7 39 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf038 : ForwardCapped.search fastCap rows 33 9 103 8 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf039 : ForwardCapped.search fastCap rows 33 9 359 2056 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf040 : ForwardCapped.search fastCap rows 32 10 231 264 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf041 : ForwardCapped.search fastCap rows 32 10 743 10504 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf042 : ForwardCapped.search fastCap rows 34 8 23 72 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf043 : ForwardCapped.search fastCap rows 34 8 151 1096 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf044 : ForwardCapped.search fastCap rows 31 11 55 72 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf045 : ForwardCapped.search fastCap rows 31 11 1079 32840 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf046 : ForwardCapped.search fastCap rows 32 10 567 8264 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf047 : ForwardCapped.search fastCap rows 33 9 311 6216 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf048 : ForwardCapped.search fastCap rows 30 12 183 1096 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf049 : ForwardCapped.search fastCap rows 29 13 2231 1096 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf050 : ForwardCapped.search fastCap rows 29 13 6327 132168 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf051 : ForwardCapped.search fastCap rows 32 10 695 11336 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf052 : ForwardCapped.search fastCap rows 28 14 439 7240 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf053 : ForwardCapped.search fastCap rows 28 14 8631 531528 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf054 : ForwardCapped.search fastCap rows 26 16 951 15432 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf055 : ForwardCapped.search fastCap rows 26 16 33719 4209736 14 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf056 : ForwardCapped.search fastCap rows 27 15 17335 3685448 14 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped.ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0000 : ForwardCapped.search fastCap rows 41 1 0 0 23 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0001 : ForwardCapped.search fastCap rows 39 3 1 0 22 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0002 : ForwardCapped.search fastCap rows 37 5 21 64 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 21) (banned := 64) (need := 19) rejectedLeaf001 rejectedLeaf002

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0003 : ForwardCapped.search fastCap rows 38 4 5 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 4) (prior := 5) (banned := 0) (need := 20) rejectedLeaf000 branch0002

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0004 : ForwardCapped.search fastCap rows 36 6 13 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 13) (banned := 0) (need := 19) rejectedLeaf003 rejectedLeaf004

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0005 : ForwardCapped.search fastCap rows 32 10 237 768 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 237) (banned := 768) (need := 16) rejectedLeaf007 rejectedLeaf008

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0006 : ForwardCapped.search fastCap rows 33 9 237 768 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 237) (banned := 768) (need := 16) (by decide +kernel) branch0005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0007 : ForwardCapped.search fastCap rows 34 8 237 768 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 237) (banned := 768) (need := 16) (by decide +kernel) branch0006

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0008 : ForwardCapped.search fastCap rows 35 7 109 512 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 109) (banned := 512) (need := 17) rejectedLeaf006 branch0007

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0009 : ForwardCapped.search fastCap rows 36 6 45 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 45) (banned := 0) (need := 18) rejectedLeaf005 branch0008

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0010 : ForwardCapped.search fastCap rows 37 5 13 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 13) (banned := 0) (need := 19) branch0004 branch0009

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0011 : ForwardCapped.search fastCap rows 34 8 157 96 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 157) (banned := 96) (need := 17) rejectedLeaf010 rejectedLeaf011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0012 : ForwardCapped.search fastCap rows 35 7 29 96 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 29) (banned := 96) (need := 18) rejectedLeaf009 branch0011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0013 : ForwardCapped.search fastCap rows 36 6 29 96 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 29) (banned := 96) (need := 18) (by decide +kernel) branch0012

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0014 : ForwardCapped.search fastCap rows 37 5 29 96 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 29) (banned := 96) (need := 18) (by decide +kernel) branch0013

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0015 : ForwardCapped.search fastCap rows 38 4 13 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 4) (prior := 13) (banned := 0) (need := 19) branch0010 branch0014

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0016 : ForwardCapped.search fastCap rows 39 3 5 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 3) (prior := 5) (banned := 0) (need := 20) branch0003 branch0015

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0017 : ForwardCapped.search fastCap rows 40 2 1 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 2) (prior := 1) (banned := 0) (need := 21) branch0001 branch0016

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0018 : ForwardCapped.search fastCap rows 34 8 115 128 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 115) (banned := 128) (need := 17) rejectedLeaf015 rejectedLeaf016

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0019 : ForwardCapped.search fastCap rows 35 7 115 128 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 115) (banned := 128) (need := 17) (by decide +kernel) branch0018

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0020 : ForwardCapped.search fastCap rows 36 6 51 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 51) (banned := 0) (need := 18) rejectedLeaf014 branch0019

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0021 : ForwardCapped.search fastCap rows 37 5 19 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 19) (banned := 0) (need := 19) rejectedLeaf013 branch0020

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0022 : ForwardCapped.search fastCap rows 38 4 3 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 4) (prior := 3) (banned := 0) (need := 20) rejectedLeaf012 branch0021

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0023 : ForwardCapped.search fastCap rows 36 6 11 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 11) (banned := 0) (need := 19) rejectedLeaf017 rejectedLeaf018

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0024 : ForwardCapped.search fastCap rows 34 8 107 640 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 107) (banned := 640) (need := 17) rejectedLeaf020 rejectedLeaf021

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0025 : ForwardCapped.search fastCap rows 35 7 107 640 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 107) (banned := 640) (need := 17) (by decide +kernel) branch0024

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0026 : ForwardCapped.search fastCap rows 36 6 43 128 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 43) (banned := 128) (need := 18) rejectedLeaf019 branch0025

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0027 : ForwardCapped.search fastCap rows 37 5 11 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 11) (banned := 0) (need := 19) branch0023 branch0026

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0028 : ForwardCapped.search fastCap rows 35 7 27 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 27) (banned := 0) (need := 18) rejectedLeaf022 rejectedLeaf023

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0029 : ForwardCapped.search fastCap rows 32 10 91 512 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 91) (banned := 512) (need := 17) rejectedLeaf024 rejectedLeaf025

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0030 : ForwardCapped.search fastCap rows 33 9 91 512 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 91) (banned := 512) (need := 17) (by decide +kernel) branch0029

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0031 : ForwardCapped.search fastCap rows 34 8 91 512 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 91) (banned := 512) (need := 17) branch0030 rejectedLeaf026

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0032 : ForwardCapped.search fastCap rows 31 11 475 5632 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 30) (point := 11) (prior := 475) (banned := 5632) (need := 15) rejectedLeaf028 rejectedLeaf029

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0033 : ForwardCapped.search fastCap rows 32 10 475 5632 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 475) (banned := 5632) (need := 15) (by decide +kernel) branch0032

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0034 : ForwardCapped.search fastCap rows 33 9 475 5632 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 475) (banned := 5632) (need := 15) (by decide +kernel) branch0033

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0035 : ForwardCapped.search fastCap rows 34 8 219 1536 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 219) (banned := 1536) (need := 16) rejectedLeaf027 branch0034

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0036 : ForwardCapped.search fastCap rows 35 7 91 512 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 91) (banned := 512) (need := 17) branch0031 branch0035

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0037 : ForwardCapped.search fastCap rows 36 6 27 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 27) (banned := 0) (need := 18) branch0028 branch0036

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0038 : ForwardCapped.search fastCap rows 33 9 59 192 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 59) (banned := 192) (need := 17) rejectedLeaf030 rejectedLeaf031

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0039 : ForwardCapped.search fastCap rows 33 9 315 4288 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 315) (banned := 4288) (need := 16) rejectedLeaf032 rejectedLeaf033

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0040 : ForwardCapped.search fastCap rows 34 8 59 192 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 59) (banned := 192) (need := 17) branch0038 branch0039

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0041 : ForwardCapped.search fastCap rows 35 7 59 192 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 59) (banned := 192) (need := 17) (by decide +kernel) branch0040

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0042 : ForwardCapped.search fastCap rows 36 6 59 192 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 59) (banned := 192) (need := 17) (by decide +kernel) branch0041

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0043 : ForwardCapped.search fastCap rows 37 5 27 0 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 27) (banned := 0) (need := 18) branch0037 branch0042

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0044 : ForwardCapped.search fastCap rows 38 4 11 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 4) (prior := 11) (banned := 0) (need := 19) branch0027 branch0043

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0045 : ForwardCapped.search fastCap rows 39 3 3 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 3) (prior := 3) (banned := 0) (need := 20) branch0022 branch0044

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0046 : ForwardCapped.search fastCap rows 35 7 71 8 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 71) (banned := 8) (need := 18) rejectedLeaf035 rejectedLeaf036

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0047 : ForwardCapped.search fastCap rows 36 6 7 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 7) (banned := 8) (need := 19) rejectedLeaf034 branch0046

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0048 : ForwardCapped.search fastCap rows 34 8 103 8 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 103) (banned := 8) (need := 17) rejectedLeaf038 rejectedLeaf039

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0049 : ForwardCapped.search fastCap rows 33 9 231 264 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 231) (banned := 264) (need := 16) rejectedLeaf040 rejectedLeaf041

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0050 : ForwardCapped.search fastCap rows 34 8 231 264 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 231) (banned := 264) (need := 16) (by decide +kernel) branch0049

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0051 : ForwardCapped.search fastCap rows 35 7 103 8 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 103) (banned := 8) (need := 17) branch0048 branch0050

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0052 : ForwardCapped.search fastCap rows 36 6 39 8 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 39) (banned := 8) (need := 18) rejectedLeaf037 branch0051

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0053 : ForwardCapped.search fastCap rows 37 5 7 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 7) (banned := 8) (need := 19) branch0047 branch0052

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0054 : ForwardCapped.search fastCap rows 35 7 23 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 23) (banned := 72) (need := 18) rejectedLeaf042 rejectedLeaf043

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0055 : ForwardCapped.search fastCap rows 36 6 23 72 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 23) (banned := 72) (need := 18) (by decide +kernel) branch0054

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0056 : ForwardCapped.search fastCap rows 32 10 55 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 55) (banned := 72) (need := 17) rejectedLeaf044 rejectedLeaf045

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0057 : ForwardCapped.search fastCap rows 33 9 55 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 55) (banned := 72) (need := 17) branch0056 rejectedLeaf046

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0058 : ForwardCapped.search fastCap rows 34 8 55 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 55) (banned := 72) (need := 17) branch0057 rejectedLeaf047

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0059 : ForwardCapped.search fastCap rows 30 12 2231 1096 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 29) (point := 12) (prior := 2231) (banned := 1096) (need := 15) rejectedLeaf049 rejectedLeaf050

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0060 : ForwardCapped.search fastCap rows 31 11 183 1096 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 30) (point := 11) (prior := 183) (banned := 1096) (need := 16) rejectedLeaf048 branch0059

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0061 : ForwardCapped.search fastCap rows 32 10 183 1096 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 183) (banned := 1096) (need := 16) (by decide +kernel) branch0060

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0062 : ForwardCapped.search fastCap rows 33 9 183 1096 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 183) (banned := 1096) (need := 16) branch0061 rejectedLeaf051

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0063 : ForwardCapped.search fastCap rows 29 13 439 7240 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 28) (point := 13) (prior := 439) (banned := 7240) (need := 15) rejectedLeaf052 rejectedLeaf053

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0064 : ForwardCapped.search fastCap rows 30 12 439 7240 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 29) (point := 12) (prior := 439) (banned := 7240) (need := 15) (by decide +kernel) branch0063

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0065 : ForwardCapped.search fastCap rows 31 11 439 7240 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 30) (point := 11) (prior := 439) (banned := 7240) (need := 15) (by decide +kernel) branch0064

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0066 : ForwardCapped.search fastCap rows 32 10 439 7240 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 439) (banned := 7240) (need := 15) (by decide +kernel) branch0065

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0067 : ForwardCapped.search fastCap rows 27 15 951 15432 15 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 26) (point := 15) (prior := 951) (banned := 15432) (need := 14) rejectedLeaf054 rejectedLeaf055

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0068 : ForwardCapped.search fastCap rows 28 14 951 15432 15 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 27) (point := 14) (prior := 951) (banned := 15432) (need := 14) branch0067 rejectedLeaf056

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0069 : ForwardCapped.search fastCap rows 29 13 951 15432 15 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 28) (point := 13) (prior := 951) (banned := 15432) (need := 14) (by decide +kernel) branch0068

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0070 : ForwardCapped.search fastCap rows 30 12 951 15432 15 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 29) (point := 12) (prior := 951) (banned := 15432) (need := 14) (by decide +kernel) branch0069

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0071 : ForwardCapped.search fastCap rows 31 11 951 15432 15 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 30) (point := 11) (prior := 951) (banned := 15432) (need := 14) (by decide +kernel) branch0070

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0072 : ForwardCapped.search fastCap rows 32 10 951 15432 15 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 10) (prior := 951) (banned := 15432) (need := 14) (by decide +kernel) branch0071

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0073 : ForwardCapped.search fastCap rows 33 9 439 7240 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 9) (prior := 439) (banned := 7240) (need := 15) branch0066 branch0072

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0074 : ForwardCapped.search fastCap rows 34 8 183 1096 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 8) (prior := 183) (banned := 1096) (need := 16) branch0062 branch0073

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0075 : ForwardCapped.search fastCap rows 35 7 55 72 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 7) (prior := 55) (banned := 72) (need := 17) branch0058 branch0074

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0076 : ForwardCapped.search fastCap rows 36 6 55 72 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 6) (prior := 55) (banned := 72) (need := 17) (by decide +kernel) branch0075

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0077 : ForwardCapped.search fastCap rows 37 5 23 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 5) (prior := 23) (banned := 72) (need := 18) branch0055 branch0076

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0078 : ForwardCapped.search fastCap rows 38 4 7 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 4) (prior := 7) (banned := 8) (need := 19) branch0053 branch0077

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0079 : ForwardCapped.search fastCap rows 39 3 7 8 20 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 38) (point := 3) (prior := 7) (banned := 8) (need := 19) (by decide +kernel) branch0078

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0080 : ForwardCapped.search fastCap rows 40 2 3 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 2) (prior := 3) (banned := 0) (need := 20) branch0045 branch0079

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0081 : ForwardCapped.search fastCap rows 41 1 1 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 40) (point := 1) (prior := 1) (banned := 0) (need := 21) branch0017 branch0080

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0082 : ForwardCapped.search fastCap rows 42 0 0 0 23 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 41) (point := 0) (prior := 0) (banned := 0) (need := 22) branch0000 branch0081

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejected : ForwardCapped.search fastCap rows 42 0 0 0 23 = false := branch0082

end FourTermInterval.Capped.ForwardCap42

namespace FourTermInterval.Capped

namespace ForwardCap42

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 42) : count selection 0 42 ≤ 22 := by
  apply ForwardCapped.upper ForwardCap41.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22] := extend ForwardCap41.all upper_bound

end ForwardCap42
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap43

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 43) : count selection 0 43 ≤ 23 :=
  next ForwardCap42.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23] := extend ForwardCap42.all upper_bound

end ForwardCap43
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows02 : List (ForwardCapped.Rule 44) :=
  [(forward 44 0 1 (by decide +kernel) (by decide +kernel)).cached 7 8 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows03 : List (ForwardCapped.Rule 44) :=
  [(forward 44 1 1 (by decide +kernel) (by decide +kernel)).cached 14 16 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows04 : List (ForwardCapped.Rule 44) :=
  [(forward 44 2 1 (by decide +kernel) (by decide +kernel)).cached 28 32 (by decide +kernel),
   (forward 44 0 2 (by decide +kernel) (by decide +kernel)).cached 21 64 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows05 : List (ForwardCapped.Rule 44) :=
  [(forward 44 3 1 (by decide +kernel) (by decide +kernel)).cached 56 64 (by decide +kernel),
   (forward 44 1 2 (by decide +kernel) (by decide +kernel)).cached 42 128 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows06 : List (ForwardCapped.Rule 44) :=
  [(forward 44 4 1 (by decide +kernel) (by decide +kernel)).cached 112 128 (by decide +kernel),
   (forward 44 2 2 (by decide +kernel) (by decide +kernel)).cached 84 256 (by decide +kernel),
   (forward 44 0 3 (by decide +kernel) (by decide +kernel)).cached 73 512 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows07 : List (ForwardCapped.Rule 44) :=
  [(forward 44 5 1 (by decide +kernel) (by decide +kernel)).cached 224 256 (by decide +kernel),
   (forward 44 3 2 (by decide +kernel) (by decide +kernel)).cached 168 512 (by decide +kernel),
   (forward 44 1 3 (by decide +kernel) (by decide +kernel)).cached 146 1024 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows08 : List (ForwardCapped.Rule 44) :=
  [(forward 44 6 1 (by decide +kernel) (by decide +kernel)).cached 448 512 (by decide +kernel),
   (forward 44 4 2 (by decide +kernel) (by decide +kernel)).cached 336 1024 (by decide +kernel),
   (forward 44 2 3 (by decide +kernel) (by decide +kernel)).cached 292 2048 (by decide +kernel),
   (forward 44 0 4 (by decide +kernel) (by decide +kernel)).cached 273 4096 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows09 : List (ForwardCapped.Rule 44) :=
  [(forward 44 7 1 (by decide +kernel) (by decide +kernel)).cached 896 1024 (by decide +kernel),
   (forward 44 5 2 (by decide +kernel) (by decide +kernel)).cached 672 2048 (by decide +kernel),
   (forward 44 3 3 (by decide +kernel) (by decide +kernel)).cached 584 4096 (by decide +kernel),
   (forward 44 1 4 (by decide +kernel) (by decide +kernel)).cached 546 8192 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows10 : List (ForwardCapped.Rule 44) :=
  [(forward 44 8 1 (by decide +kernel) (by decide +kernel)).cached 1792 2048 (by decide +kernel),
   (forward 44 6 2 (by decide +kernel) (by decide +kernel)).cached 1344 4096 (by decide +kernel),
   (forward 44 4 3 (by decide +kernel) (by decide +kernel)).cached 1168 8192 (by decide +kernel),
   (forward 44 2 4 (by decide +kernel) (by decide +kernel)).cached 1092 16384 (by decide +kernel),
   (forward 44 0 5 (by decide +kernel) (by decide +kernel)).cached 1057 32768 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows11 : List (ForwardCapped.Rule 44) :=
  [(forward 44 9 1 (by decide +kernel) (by decide +kernel)).cached 3584 4096 (by decide +kernel),
   (forward 44 7 2 (by decide +kernel) (by decide +kernel)).cached 2688 8192 (by decide +kernel),
   (forward 44 5 3 (by decide +kernel) (by decide +kernel)).cached 2336 16384 (by decide +kernel),
   (forward 44 3 4 (by decide +kernel) (by decide +kernel)).cached 2184 32768 (by decide +kernel),
   (forward 44 1 5 (by decide +kernel) (by decide +kernel)).cached 2114 65536 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows12 : List (ForwardCapped.Rule 44) :=
  [(forward 44 10 1 (by decide +kernel) (by decide +kernel)).cached 7168 8192 (by decide +kernel),
   (forward 44 8 2 (by decide +kernel) (by decide +kernel)).cached 5376 16384 (by decide +kernel),
   (forward 44 6 3 (by decide +kernel) (by decide +kernel)).cached 4672 32768 (by decide +kernel),
   (forward 44 4 4 (by decide +kernel) (by decide +kernel)).cached 4368 65536 (by decide +kernel),
   (forward 44 2 5 (by decide +kernel) (by decide +kernel)).cached 4228 131072 (by decide +kernel),
   (forward 44 0 6 (by decide +kernel) (by decide +kernel)).cached 4161 262144 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows13 : List (ForwardCapped.Rule 44) :=
  [(forward 44 11 1 (by decide +kernel) (by decide +kernel)).cached 14336 16384 (by decide +kernel),
   (forward 44 9 2 (by decide +kernel) (by decide +kernel)).cached 10752 32768 (by decide +kernel),
   (forward 44 7 3 (by decide +kernel) (by decide +kernel)).cached 9344 65536 (by decide +kernel),
   (forward 44 5 4 (by decide +kernel) (by decide +kernel)).cached 8736 131072 (by decide +kernel),
   (forward 44 3 5 (by decide +kernel) (by decide +kernel)).cached 8456 262144 (by decide +kernel),
   (forward 44 1 6 (by decide +kernel) (by decide +kernel)).cached 8322 524288 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows14 : List (ForwardCapped.Rule 44) :=
  [(forward 44 12 1 (by decide +kernel) (by decide +kernel)).cached 28672 32768 (by decide +kernel),
   (forward 44 10 2 (by decide +kernel) (by decide +kernel)).cached 21504 65536 (by decide +kernel),
   (forward 44 8 3 (by decide +kernel) (by decide +kernel)).cached 18688 131072 (by decide +kernel),
   (forward 44 6 4 (by decide +kernel) (by decide +kernel)).cached 17472 262144 (by decide +kernel),
   (forward 44 4 5 (by decide +kernel) (by decide +kernel)).cached 16912 524288 (by decide +kernel),
   (forward 44 2 6 (by decide +kernel) (by decide +kernel)).cached 16644 1048576 (by decide +kernel),
   (forward 44 0 7 (by decide +kernel) (by decide +kernel)).cached 16513 2097152 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows15 : List (ForwardCapped.Rule 44) :=
  [(forward 44 13 1 (by decide +kernel) (by decide +kernel)).cached 57344 65536 (by decide +kernel),
   (forward 44 11 2 (by decide +kernel) (by decide +kernel)).cached 43008 131072 (by decide +kernel),
   (forward 44 9 3 (by decide +kernel) (by decide +kernel)).cached 37376 262144 (by decide +kernel),
   (forward 44 7 4 (by decide +kernel) (by decide +kernel)).cached 34944 524288 (by decide +kernel),
   (forward 44 5 5 (by decide +kernel) (by decide +kernel)).cached 33824 1048576 (by decide +kernel),
   (forward 44 3 6 (by decide +kernel) (by decide +kernel)).cached 33288 2097152 (by decide +kernel),
   (forward 44 1 7 (by decide +kernel) (by decide +kernel)).cached 33026 4194304 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows16 : List (ForwardCapped.Rule 44) :=
  [(forward 44 14 1 (by decide +kernel) (by decide +kernel)).cached 114688 131072 (by decide +kernel),
   (forward 44 12 2 (by decide +kernel) (by decide +kernel)).cached 86016 262144 (by decide +kernel),
   (forward 44 10 3 (by decide +kernel) (by decide +kernel)).cached 74752 524288 (by decide +kernel),
   (forward 44 8 4 (by decide +kernel) (by decide +kernel)).cached 69888 1048576 (by decide +kernel),
   (forward 44 6 5 (by decide +kernel) (by decide +kernel)).cached 67648 2097152 (by decide +kernel),
   (forward 44 4 6 (by decide +kernel) (by decide +kernel)).cached 66576 4194304 (by decide +kernel),
   (forward 44 2 7 (by decide +kernel) (by decide +kernel)).cached 66052 8388608 (by decide +kernel),
   (forward 44 0 8 (by decide +kernel) (by decide +kernel)).cached 65793 16777216 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows17 : List (ForwardCapped.Rule 44) :=
  [(forward 44 15 1 (by decide +kernel) (by decide +kernel)).cached 229376 262144 (by decide +kernel),
   (forward 44 13 2 (by decide +kernel) (by decide +kernel)).cached 172032 524288 (by decide +kernel),
   (forward 44 11 3 (by decide +kernel) (by decide +kernel)).cached 149504 1048576 (by decide +kernel),
   (forward 44 9 4 (by decide +kernel) (by decide +kernel)).cached 139776 2097152 (by decide +kernel),
   (forward 44 7 5 (by decide +kernel) (by decide +kernel)).cached 135296 4194304 (by decide +kernel),
   (forward 44 5 6 (by decide +kernel) (by decide +kernel)).cached 133152 8388608 (by decide +kernel),
   (forward 44 3 7 (by decide +kernel) (by decide +kernel)).cached 132104 16777216 (by decide +kernel),
   (forward 44 1 8 (by decide +kernel) (by decide +kernel)).cached 131586 33554432 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows18 : List (ForwardCapped.Rule 44) :=
  [(forward 44 16 1 (by decide +kernel) (by decide +kernel)).cached 458752 524288 (by decide +kernel),
   (forward 44 14 2 (by decide +kernel) (by decide +kernel)).cached 344064 1048576 (by decide +kernel),
   (forward 44 12 3 (by decide +kernel) (by decide +kernel)).cached 299008 2097152 (by decide +kernel),
   (forward 44 10 4 (by decide +kernel) (by decide +kernel)).cached 279552 4194304 (by decide +kernel),
   (forward 44 8 5 (by decide +kernel) (by decide +kernel)).cached 270592 8388608 (by decide +kernel),
   (forward 44 6 6 (by decide +kernel) (by decide +kernel)).cached 266304 16777216 (by decide +kernel),
   (forward 44 4 7 (by decide +kernel) (by decide +kernel)).cached 264208 33554432 (by decide +kernel),
   (forward 44 2 8 (by decide +kernel) (by decide +kernel)).cached 263172 67108864 (by decide +kernel),
   (forward 44 0 9 (by decide +kernel) (by decide +kernel)).cached 262657 134217728 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows19 : List (ForwardCapped.Rule 44) :=
  [(forward 44 17 1 (by decide +kernel) (by decide +kernel)).cached 917504 1048576 (by decide +kernel),
   (forward 44 15 2 (by decide +kernel) (by decide +kernel)).cached 688128 2097152 (by decide +kernel),
   (forward 44 13 3 (by decide +kernel) (by decide +kernel)).cached 598016 4194304 (by decide +kernel),
   (forward 44 11 4 (by decide +kernel) (by decide +kernel)).cached 559104 8388608 (by decide +kernel),
   (forward 44 9 5 (by decide +kernel) (by decide +kernel)).cached 541184 16777216 (by decide +kernel),
   (forward 44 7 6 (by decide +kernel) (by decide +kernel)).cached 532608 33554432 (by decide +kernel),
   (forward 44 5 7 (by decide +kernel) (by decide +kernel)).cached 528416 67108864 (by decide +kernel),
   (forward 44 3 8 (by decide +kernel) (by decide +kernel)).cached 526344 134217728 (by decide +kernel),
   (forward 44 1 9 (by decide +kernel) (by decide +kernel)).cached 525314 268435456 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows20 : List (ForwardCapped.Rule 44) :=
  [(forward 44 18 1 (by decide +kernel) (by decide +kernel)).cached 1835008 2097152 (by decide +kernel),
   (forward 44 16 2 (by decide +kernel) (by decide +kernel)).cached 1376256 4194304 (by decide +kernel),
   (forward 44 14 3 (by decide +kernel) (by decide +kernel)).cached 1196032 8388608 (by decide +kernel),
   (forward 44 12 4 (by decide +kernel) (by decide +kernel)).cached 1118208 16777216 (by decide +kernel),
   (forward 44 10 5 (by decide +kernel) (by decide +kernel)).cached 1082368 33554432 (by decide +kernel),
   (forward 44 8 6 (by decide +kernel) (by decide +kernel)).cached 1065216 67108864 (by decide +kernel),
   (forward 44 6 7 (by decide +kernel) (by decide +kernel)).cached 1056832 134217728 (by decide +kernel),
   (forward 44 4 8 (by decide +kernel) (by decide +kernel)).cached 1052688 268435456 (by decide +kernel),
   (forward 44 2 9 (by decide +kernel) (by decide +kernel)).cached 1050628 536870912 (by decide +kernel),
   (forward 44 0 10 (by decide +kernel) (by decide +kernel)).cached 1049601 1073741824 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows21 : List (ForwardCapped.Rule 44) :=
  [(forward 44 19 1 (by decide +kernel) (by decide +kernel)).cached 3670016 4194304 (by decide +kernel),
   (forward 44 17 2 (by decide +kernel) (by decide +kernel)).cached 2752512 8388608 (by decide +kernel),
   (forward 44 15 3 (by decide +kernel) (by decide +kernel)).cached 2392064 16777216 (by decide +kernel),
   (forward 44 13 4 (by decide +kernel) (by decide +kernel)).cached 2236416 33554432 (by decide +kernel),
   (forward 44 11 5 (by decide +kernel) (by decide +kernel)).cached 2164736 67108864 (by decide +kernel),
   (forward 44 9 6 (by decide +kernel) (by decide +kernel)).cached 2130432 134217728 (by decide +kernel),
   (forward 44 7 7 (by decide +kernel) (by decide +kernel)).cached 2113664 268435456 (by decide +kernel),
   (forward 44 5 8 (by decide +kernel) (by decide +kernel)).cached 2105376 536870912 (by decide +kernel),
   (forward 44 3 9 (by decide +kernel) (by decide +kernel)).cached 2101256 1073741824 (by decide +kernel),
   (forward 44 1 10 (by decide +kernel) (by decide +kernel)).cached 2099202 2147483648 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows22 : List (ForwardCapped.Rule 44) :=
  [(forward 44 20 1 (by decide +kernel) (by decide +kernel)).cached 7340032 8388608 (by decide +kernel),
   (forward 44 18 2 (by decide +kernel) (by decide +kernel)).cached 5505024 16777216 (by decide +kernel),
   (forward 44 16 3 (by decide +kernel) (by decide +kernel)).cached 4784128 33554432 (by decide +kernel),
   (forward 44 14 4 (by decide +kernel) (by decide +kernel)).cached 4472832 67108864 (by decide +kernel),
   (forward 44 12 5 (by decide +kernel) (by decide +kernel)).cached 4329472 134217728 (by decide +kernel),
   (forward 44 10 6 (by decide +kernel) (by decide +kernel)).cached 4260864 268435456 (by decide +kernel),
   (forward 44 8 7 (by decide +kernel) (by decide +kernel)).cached 4227328 536870912 (by decide +kernel),
   (forward 44 6 8 (by decide +kernel) (by decide +kernel)).cached 4210752 1073741824 (by decide +kernel),
   (forward 44 4 9 (by decide +kernel) (by decide +kernel)).cached 4202512 2147483648 (by decide +kernel),
   (forward 44 2 10 (by decide +kernel) (by decide +kernel)).cached 4198404 4294967296 (by decide +kernel),
   (forward 44 0 11 (by decide +kernel) (by decide +kernel)).cached 4196353 8589934592 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows23 : List (ForwardCapped.Rule 44) :=
  [(forward 44 21 1 (by decide +kernel) (by decide +kernel)).cached 14680064 16777216 (by decide +kernel),
   (forward 44 19 2 (by decide +kernel) (by decide +kernel)).cached 11010048 33554432 (by decide +kernel),
   (forward 44 17 3 (by decide +kernel) (by decide +kernel)).cached 9568256 67108864 (by decide +kernel),
   (forward 44 15 4 (by decide +kernel) (by decide +kernel)).cached 8945664 134217728 (by decide +kernel),
   (forward 44 13 5 (by decide +kernel) (by decide +kernel)).cached 8658944 268435456 (by decide +kernel),
   (forward 44 11 6 (by decide +kernel) (by decide +kernel)).cached 8521728 536870912 (by decide +kernel),
   (forward 44 9 7 (by decide +kernel) (by decide +kernel)).cached 8454656 1073741824 (by decide +kernel),
   (forward 44 7 8 (by decide +kernel) (by decide +kernel)).cached 8421504 2147483648 (by decide +kernel),
   (forward 44 5 9 (by decide +kernel) (by decide +kernel)).cached 8405024 4294967296 (by decide +kernel),
   (forward 44 3 10 (by decide +kernel) (by decide +kernel)).cached 8396808 8589934592 (by decide +kernel),
   (forward 44 1 11 (by decide +kernel) (by decide +kernel)).cached 8392706 17179869184 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows24 : List (ForwardCapped.Rule 44) :=
  [(forward 44 22 1 (by decide +kernel) (by decide +kernel)).cached 29360128 33554432 (by decide +kernel),
   (forward 44 20 2 (by decide +kernel) (by decide +kernel)).cached 22020096 67108864 (by decide +kernel),
   (forward 44 18 3 (by decide +kernel) (by decide +kernel)).cached 19136512 134217728 (by decide +kernel),
   (forward 44 16 4 (by decide +kernel) (by decide +kernel)).cached 17891328 268435456 (by decide +kernel),
   (forward 44 14 5 (by decide +kernel) (by decide +kernel)).cached 17317888 536870912 (by decide +kernel),
   (forward 44 12 6 (by decide +kernel) (by decide +kernel)).cached 17043456 1073741824 (by decide +kernel),
   (forward 44 10 7 (by decide +kernel) (by decide +kernel)).cached 16909312 2147483648 (by decide +kernel),
   (forward 44 8 8 (by decide +kernel) (by decide +kernel)).cached 16843008 4294967296 (by decide +kernel),
   (forward 44 6 9 (by decide +kernel) (by decide +kernel)).cached 16810048 8589934592 (by decide +kernel),
   (forward 44 4 10 (by decide +kernel) (by decide +kernel)).cached 16793616 17179869184 (by decide +kernel),
   (forward 44 2 11 (by decide +kernel) (by decide +kernel)).cached 16785412 34359738368 (by decide +kernel),
   (forward 44 0 12 (by decide +kernel) (by decide +kernel)).cached 16781313 68719476736 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows25 : List (ForwardCapped.Rule 44) :=
  [(forward 44 23 1 (by decide +kernel) (by decide +kernel)).cached 58720256 67108864 (by decide +kernel),
   (forward 44 21 2 (by decide +kernel) (by decide +kernel)).cached 44040192 134217728 (by decide +kernel),
   (forward 44 19 3 (by decide +kernel) (by decide +kernel)).cached 38273024 268435456 (by decide +kernel),
   (forward 44 17 4 (by decide +kernel) (by decide +kernel)).cached 35782656 536870912 (by decide +kernel),
   (forward 44 15 5 (by decide +kernel) (by decide +kernel)).cached 34635776 1073741824 (by decide +kernel),
   (forward 44 13 6 (by decide +kernel) (by decide +kernel)).cached 34086912 2147483648 (by decide +kernel),
   (forward 44 11 7 (by decide +kernel) (by decide +kernel)).cached 33818624 4294967296 (by decide +kernel),
   (forward 44 9 8 (by decide +kernel) (by decide +kernel)).cached 33686016 8589934592 (by decide +kernel),
   (forward 44 7 9 (by decide +kernel) (by decide +kernel)).cached 33620096 17179869184 (by decide +kernel),
   (forward 44 5 10 (by decide +kernel) (by decide +kernel)).cached 33587232 34359738368 (by decide +kernel),
   (forward 44 3 11 (by decide +kernel) (by decide +kernel)).cached 33570824 68719476736 (by decide +kernel),
   (forward 44 1 12 (by decide +kernel) (by decide +kernel)).cached 33562626 137438953472 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows26 : List (ForwardCapped.Rule 44) :=
  [(forward 44 24 1 (by decide +kernel) (by decide +kernel)).cached 117440512 134217728 (by decide +kernel),
   (forward 44 22 2 (by decide +kernel) (by decide +kernel)).cached 88080384 268435456 (by decide +kernel),
   (forward 44 20 3 (by decide +kernel) (by decide +kernel)).cached 76546048 536870912 (by decide +kernel),
   (forward 44 18 4 (by decide +kernel) (by decide +kernel)).cached 71565312 1073741824 (by decide +kernel),
   (forward 44 16 5 (by decide +kernel) (by decide +kernel)).cached 69271552 2147483648 (by decide +kernel),
   (forward 44 14 6 (by decide +kernel) (by decide +kernel)).cached 68173824 4294967296 (by decide +kernel),
   (forward 44 12 7 (by decide +kernel) (by decide +kernel)).cached 67637248 8589934592 (by decide +kernel),
   (forward 44 10 8 (by decide +kernel) (by decide +kernel)).cached 67372032 17179869184 (by decide +kernel),
   (forward 44 8 9 (by decide +kernel) (by decide +kernel)).cached 67240192 34359738368 (by decide +kernel),
   (forward 44 6 10 (by decide +kernel) (by decide +kernel)).cached 67174464 68719476736 (by decide +kernel),
   (forward 44 4 11 (by decide +kernel) (by decide +kernel)).cached 67141648 137438953472 (by decide +kernel),
   (forward 44 2 12 (by decide +kernel) (by decide +kernel)).cached 67125252 274877906944 (by decide +kernel),
   (forward 44 0 13 (by decide +kernel) (by decide +kernel)).cached 67117057 549755813888 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows27 : List (ForwardCapped.Rule 44) :=
  [(forward 44 25 1 (by decide +kernel) (by decide +kernel)).cached 234881024 268435456 (by decide +kernel),
   (forward 44 23 2 (by decide +kernel) (by decide +kernel)).cached 176160768 536870912 (by decide +kernel),
   (forward 44 21 3 (by decide +kernel) (by decide +kernel)).cached 153092096 1073741824 (by decide +kernel),
   (forward 44 19 4 (by decide +kernel) (by decide +kernel)).cached 143130624 2147483648 (by decide +kernel),
   (forward 44 17 5 (by decide +kernel) (by decide +kernel)).cached 138543104 4294967296 (by decide +kernel),
   (forward 44 15 6 (by decide +kernel) (by decide +kernel)).cached 136347648 8589934592 (by decide +kernel),
   (forward 44 13 7 (by decide +kernel) (by decide +kernel)).cached 135274496 17179869184 (by decide +kernel),
   (forward 44 11 8 (by decide +kernel) (by decide +kernel)).cached 134744064 34359738368 (by decide +kernel),
   (forward 44 9 9 (by decide +kernel) (by decide +kernel)).cached 134480384 68719476736 (by decide +kernel),
   (forward 44 7 10 (by decide +kernel) (by decide +kernel)).cached 134348928 137438953472 (by decide +kernel),
   (forward 44 5 11 (by decide +kernel) (by decide +kernel)).cached 134283296 274877906944 (by decide +kernel),
   (forward 44 3 12 (by decide +kernel) (by decide +kernel)).cached 134250504 549755813888 (by decide +kernel),
   (forward 44 1 13 (by decide +kernel) (by decide +kernel)).cached 134234114 1099511627776 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows28 : List (ForwardCapped.Rule 44) :=
  [(forward 44 26 1 (by decide +kernel) (by decide +kernel)).cached 469762048 536870912 (by decide +kernel),
   (forward 44 24 2 (by decide +kernel) (by decide +kernel)).cached 352321536 1073741824 (by decide +kernel),
   (forward 44 22 3 (by decide +kernel) (by decide +kernel)).cached 306184192 2147483648 (by decide +kernel),
   (forward 44 20 4 (by decide +kernel) (by decide +kernel)).cached 286261248 4294967296 (by decide +kernel),
   (forward 44 18 5 (by decide +kernel) (by decide +kernel)).cached 277086208 8589934592 (by decide +kernel),
   (forward 44 16 6 (by decide +kernel) (by decide +kernel)).cached 272695296 17179869184 (by decide +kernel),
   (forward 44 14 7 (by decide +kernel) (by decide +kernel)).cached 270548992 34359738368 (by decide +kernel),
   (forward 44 12 8 (by decide +kernel) (by decide +kernel)).cached 269488128 68719476736 (by decide +kernel),
   (forward 44 10 9 (by decide +kernel) (by decide +kernel)).cached 268960768 137438953472 (by decide +kernel),
   (forward 44 8 10 (by decide +kernel) (by decide +kernel)).cached 268697856 274877906944 (by decide +kernel),
   (forward 44 6 11 (by decide +kernel) (by decide +kernel)).cached 268566592 549755813888 (by decide +kernel),
   (forward 44 4 12 (by decide +kernel) (by decide +kernel)).cached 268501008 1099511627776 (by decide +kernel),
   (forward 44 2 13 (by decide +kernel) (by decide +kernel)).cached 268468228 2199023255552 (by decide +kernel),
   (forward 44 0 14 (by decide +kernel) (by decide +kernel)).cached 268451841 4398046511104 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows29 : List (ForwardCapped.Rule 44) :=
  [(forward 44 27 1 (by decide +kernel) (by decide +kernel)).cached 939524096 1073741824 (by decide +kernel),
   (forward 44 25 2 (by decide +kernel) (by decide +kernel)).cached 704643072 2147483648 (by decide +kernel),
   (forward 44 23 3 (by decide +kernel) (by decide +kernel)).cached 612368384 4294967296 (by decide +kernel),
   (forward 44 21 4 (by decide +kernel) (by decide +kernel)).cached 572522496 8589934592 (by decide +kernel),
   (forward 44 19 5 (by decide +kernel) (by decide +kernel)).cached 554172416 17179869184 (by decide +kernel),
   (forward 44 17 6 (by decide +kernel) (by decide +kernel)).cached 545390592 34359738368 (by decide +kernel),
   (forward 44 15 7 (by decide +kernel) (by decide +kernel)).cached 541097984 68719476736 (by decide +kernel),
   (forward 44 13 8 (by decide +kernel) (by decide +kernel)).cached 538976256 137438953472 (by decide +kernel),
   (forward 44 11 9 (by decide +kernel) (by decide +kernel)).cached 537921536 274877906944 (by decide +kernel),
   (forward 44 9 10 (by decide +kernel) (by decide +kernel)).cached 537395712 549755813888 (by decide +kernel),
   (forward 44 7 11 (by decide +kernel) (by decide +kernel)).cached 537133184 1099511627776 (by decide +kernel),
   (forward 44 5 12 (by decide +kernel) (by decide +kernel)).cached 537002016 2199023255552 (by decide +kernel),
   (forward 44 3 13 (by decide +kernel) (by decide +kernel)).cached 536936456 4398046511104 (by decide +kernel),
   (forward 44 1 14 (by decide +kernel) (by decide +kernel)).cached 536903682 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows30 : List (ForwardCapped.Rule 44) :=
  [(forward 44 28 1 (by decide +kernel) (by decide +kernel)).cached 1879048192 2147483648 (by decide +kernel),
   (forward 44 26 2 (by decide +kernel) (by decide +kernel)).cached 1409286144 4294967296 (by decide +kernel),
   (forward 44 24 3 (by decide +kernel) (by decide +kernel)).cached 1224736768 8589934592 (by decide +kernel),
   (forward 44 22 4 (by decide +kernel) (by decide +kernel)).cached 1145044992 17179869184 (by decide +kernel),
   (forward 44 20 5 (by decide +kernel) (by decide +kernel)).cached 1108344832 34359738368 (by decide +kernel),
   (forward 44 18 6 (by decide +kernel) (by decide +kernel)).cached 1090781184 68719476736 (by decide +kernel),
   (forward 44 16 7 (by decide +kernel) (by decide +kernel)).cached 1082195968 137438953472 (by decide +kernel),
   (forward 44 14 8 (by decide +kernel) (by decide +kernel)).cached 1077952512 274877906944 (by decide +kernel),
   (forward 44 12 9 (by decide +kernel) (by decide +kernel)).cached 1075843072 549755813888 (by decide +kernel),
   (forward 44 10 10 (by decide +kernel) (by decide +kernel)).cached 1074791424 1099511627776 (by decide +kernel),
   (forward 44 8 11 (by decide +kernel) (by decide +kernel)).cached 1074266368 2199023255552 (by decide +kernel),
   (forward 44 6 12 (by decide +kernel) (by decide +kernel)).cached 1074004032 4398046511104 (by decide +kernel),
   (forward 44 4 13 (by decide +kernel) (by decide +kernel)).cached 1073872912 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows31 : List (ForwardCapped.Rule 44) :=
  [(forward 44 29 1 (by decide +kernel) (by decide +kernel)).cached 3758096384 4294967296 (by decide +kernel),
   (forward 44 27 2 (by decide +kernel) (by decide +kernel)).cached 2818572288 8589934592 (by decide +kernel),
   (forward 44 25 3 (by decide +kernel) (by decide +kernel)).cached 2449473536 17179869184 (by decide +kernel),
   (forward 44 23 4 (by decide +kernel) (by decide +kernel)).cached 2290089984 34359738368 (by decide +kernel),
   (forward 44 21 5 (by decide +kernel) (by decide +kernel)).cached 2216689664 68719476736 (by decide +kernel),
   (forward 44 19 6 (by decide +kernel) (by decide +kernel)).cached 2181562368 137438953472 (by decide +kernel),
   (forward 44 17 7 (by decide +kernel) (by decide +kernel)).cached 2164391936 274877906944 (by decide +kernel),
   (forward 44 15 8 (by decide +kernel) (by decide +kernel)).cached 2155905024 549755813888 (by decide +kernel),
   (forward 44 13 9 (by decide +kernel) (by decide +kernel)).cached 2151686144 1099511627776 (by decide +kernel),
   (forward 44 11 10 (by decide +kernel) (by decide +kernel)).cached 2149582848 2199023255552 (by decide +kernel),
   (forward 44 9 11 (by decide +kernel) (by decide +kernel)).cached 2148532736 4398046511104 (by decide +kernel),
   (forward 44 7 12 (by decide +kernel) (by decide +kernel)).cached 2148008064 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows32 : List (ForwardCapped.Rule 44) :=
  [(forward 44 30 1 (by decide +kernel) (by decide +kernel)).cached 7516192768 8589934592 (by decide +kernel),
   (forward 44 28 2 (by decide +kernel) (by decide +kernel)).cached 5637144576 17179869184 (by decide +kernel),
   (forward 44 26 3 (by decide +kernel) (by decide +kernel)).cached 4898947072 34359738368 (by decide +kernel),
   (forward 44 24 4 (by decide +kernel) (by decide +kernel)).cached 4580179968 68719476736 (by decide +kernel),
   (forward 44 22 5 (by decide +kernel) (by decide +kernel)).cached 4433379328 137438953472 (by decide +kernel),
   (forward 44 20 6 (by decide +kernel) (by decide +kernel)).cached 4363124736 274877906944 (by decide +kernel),
   (forward 44 18 7 (by decide +kernel) (by decide +kernel)).cached 4328783872 549755813888 (by decide +kernel),
   (forward 44 16 8 (by decide +kernel) (by decide +kernel)).cached 4311810048 1099511627776 (by decide +kernel),
   (forward 44 14 9 (by decide +kernel) (by decide +kernel)).cached 4303372288 2199023255552 (by decide +kernel),
   (forward 44 12 10 (by decide +kernel) (by decide +kernel)).cached 4299165696 4398046511104 (by decide +kernel),
   (forward 44 10 11 (by decide +kernel) (by decide +kernel)).cached 4297065472 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows33 : List (ForwardCapped.Rule 44) :=
  [(forward 44 31 1 (by decide +kernel) (by decide +kernel)).cached 15032385536 17179869184 (by decide +kernel),
   (forward 44 29 2 (by decide +kernel) (by decide +kernel)).cached 11274289152 34359738368 (by decide +kernel),
   (forward 44 27 3 (by decide +kernel) (by decide +kernel)).cached 9797894144 68719476736 (by decide +kernel),
   (forward 44 25 4 (by decide +kernel) (by decide +kernel)).cached 9160359936 137438953472 (by decide +kernel),
   (forward 44 23 5 (by decide +kernel) (by decide +kernel)).cached 8866758656 274877906944 (by decide +kernel),
   (forward 44 21 6 (by decide +kernel) (by decide +kernel)).cached 8726249472 549755813888 (by decide +kernel),
   (forward 44 19 7 (by decide +kernel) (by decide +kernel)).cached 8657567744 1099511627776 (by decide +kernel),
   (forward 44 17 8 (by decide +kernel) (by decide +kernel)).cached 8623620096 2199023255552 (by decide +kernel),
   (forward 44 15 9 (by decide +kernel) (by decide +kernel)).cached 8606744576 4398046511104 (by decide +kernel),
   (forward 44 13 10 (by decide +kernel) (by decide +kernel)).cached 8598331392 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows34 : List (ForwardCapped.Rule 44) :=
  [(forward 44 32 1 (by decide +kernel) (by decide +kernel)).cached 30064771072 34359738368 (by decide +kernel),
   (forward 44 30 2 (by decide +kernel) (by decide +kernel)).cached 22548578304 68719476736 (by decide +kernel),
   (forward 44 28 3 (by decide +kernel) (by decide +kernel)).cached 19595788288 137438953472 (by decide +kernel),
   (forward 44 26 4 (by decide +kernel) (by decide +kernel)).cached 18320719872 274877906944 (by decide +kernel),
   (forward 44 24 5 (by decide +kernel) (by decide +kernel)).cached 17733517312 549755813888 (by decide +kernel),
   (forward 44 22 6 (by decide +kernel) (by decide +kernel)).cached 17452498944 1099511627776 (by decide +kernel),
   (forward 44 20 7 (by decide +kernel) (by decide +kernel)).cached 17315135488 2199023255552 (by decide +kernel),
   (forward 44 18 8 (by decide +kernel) (by decide +kernel)).cached 17247240192 4398046511104 (by decide +kernel),
   (forward 44 16 9 (by decide +kernel) (by decide +kernel)).cached 17213489152 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows35 : List (ForwardCapped.Rule 44) :=
  [(forward 44 33 1 (by decide +kernel) (by decide +kernel)).cached 60129542144 68719476736 (by decide +kernel),
   (forward 44 31 2 (by decide +kernel) (by decide +kernel)).cached 45097156608 137438953472 (by decide +kernel),
   (forward 44 29 3 (by decide +kernel) (by decide +kernel)).cached 39191576576 274877906944 (by decide +kernel),
   (forward 44 27 4 (by decide +kernel) (by decide +kernel)).cached 36641439744 549755813888 (by decide +kernel),
   (forward 44 25 5 (by decide +kernel) (by decide +kernel)).cached 35467034624 1099511627776 (by decide +kernel),
   (forward 44 23 6 (by decide +kernel) (by decide +kernel)).cached 34904997888 2199023255552 (by decide +kernel),
   (forward 44 21 7 (by decide +kernel) (by decide +kernel)).cached 34630270976 4398046511104 (by decide +kernel),
   (forward 44 19 8 (by decide +kernel) (by decide +kernel)).cached 34494480384 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows36 : List (ForwardCapped.Rule 44) :=
  [(forward 44 34 1 (by decide +kernel) (by decide +kernel)).cached 120259084288 137438953472 (by decide +kernel),
   (forward 44 32 2 (by decide +kernel) (by decide +kernel)).cached 90194313216 274877906944 (by decide +kernel),
   (forward 44 30 3 (by decide +kernel) (by decide +kernel)).cached 78383153152 549755813888 (by decide +kernel),
   (forward 44 28 4 (by decide +kernel) (by decide +kernel)).cached 73282879488 1099511627776 (by decide +kernel),
   (forward 44 26 5 (by decide +kernel) (by decide +kernel)).cached 70934069248 2199023255552 (by decide +kernel),
   (forward 44 24 6 (by decide +kernel) (by decide +kernel)).cached 69809995776 4398046511104 (by decide +kernel),
   (forward 44 22 7 (by decide +kernel) (by decide +kernel)).cached 69260541952 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows37 : List (ForwardCapped.Rule 44) :=
  [(forward 44 35 1 (by decide +kernel) (by decide +kernel)).cached 240518168576 274877906944 (by decide +kernel),
   (forward 44 33 2 (by decide +kernel) (by decide +kernel)).cached 180388626432 549755813888 (by decide +kernel),
   (forward 44 31 3 (by decide +kernel) (by decide +kernel)).cached 156766306304 1099511627776 (by decide +kernel),
   (forward 44 29 4 (by decide +kernel) (by decide +kernel)).cached 146565758976 2199023255552 (by decide +kernel),
   (forward 44 27 5 (by decide +kernel) (by decide +kernel)).cached 141868138496 4398046511104 (by decide +kernel),
   (forward 44 25 6 (by decide +kernel) (by decide +kernel)).cached 139619991552 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows38 : List (ForwardCapped.Rule 44) :=
  [(forward 44 36 1 (by decide +kernel) (by decide +kernel)).cached 481036337152 549755813888 (by decide +kernel),
   (forward 44 34 2 (by decide +kernel) (by decide +kernel)).cached 360777252864 1099511627776 (by decide +kernel),
   (forward 44 32 3 (by decide +kernel) (by decide +kernel)).cached 313532612608 2199023255552 (by decide +kernel),
   (forward 44 30 4 (by decide +kernel) (by decide +kernel)).cached 293131517952 4398046511104 (by decide +kernel),
   (forward 44 28 5 (by decide +kernel) (by decide +kernel)).cached 283736276992 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows39 : List (ForwardCapped.Rule 44) :=
  [(forward 44 37 1 (by decide +kernel) (by decide +kernel)).cached 962072674304 1099511627776 (by decide +kernel),
   (forward 44 35 2 (by decide +kernel) (by decide +kernel)).cached 721554505728 2199023255552 (by decide +kernel),
   (forward 44 33 3 (by decide +kernel) (by decide +kernel)).cached 627065225216 4398046511104 (by decide +kernel),
   (forward 44 31 4 (by decide +kernel) (by decide +kernel)).cached 586263035904 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows40 : List (ForwardCapped.Rule 44) :=
  [(forward 44 38 1 (by decide +kernel) (by decide +kernel)).cached 1924145348608 2199023255552 (by decide +kernel),
   (forward 44 36 2 (by decide +kernel) (by decide +kernel)).cached 1443109011456 4398046511104 (by decide +kernel),
   (forward 44 34 3 (by decide +kernel) (by decide +kernel)).cached 1254130450432 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows41 : List (ForwardCapped.Rule 44) :=
  [(forward 44 39 1 (by decide +kernel) (by decide +kernel)).cached 3848290697216 4398046511104 (by decide +kernel),
   (forward 44 37 2 (by decide +kernel) (by decide +kernel)).cached 2886218022912 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def rows42 : List (ForwardCapped.Rule 44) :=
  [(forward 44 40 1 (by decide +kernel) (by decide +kernel)).cached 7696581394432 8796093022208 (by decide +kernel)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def rows (point : Nat) : List (ForwardCapped.Rule 44) :=
  if point < 44 then (if point < 22 then (if point < 11 then (if point < 5 then (if point < 2 then [] else (if point < 3 then rows02 else (if point < 4 then rows03 else rows04))) else (if point < 8 then (if point < 6 then rows05 else (if point < 7 then rows06 else rows07)) else (if point < 9 then rows08 else (if point < 10 then rows09 else rows10)))) else (if point < 16 then (if point < 13 then (if point < 12 then rows11 else rows12) else (if point < 14 then rows13 else (if point < 15 then rows14 else rows15))) else (if point < 19 then (if point < 17 then rows16 else (if point < 18 then rows17 else rows18)) else (if point < 20 then rows19 else (if point < 21 then rows20 else rows21))))) else (if point < 33 then (if point < 27 then (if point < 24 then (if point < 23 then rows22 else rows23) else (if point < 25 then rows24 else (if point < 26 then rows25 else rows26))) else (if point < 30 then (if point < 28 then rows27 else (if point < 29 then rows28 else rows29)) else (if point < 31 then rows30 else (if point < 32 then rows31 else rows32)))) else (if point < 38 then (if point < 35 then (if point < 34 then rows33 else rows34) else (if point < 36 then rows35 else (if point < 37 then rows36 else rows37))) else (if point < 41 then (if point < 39 then rows38 else (if point < 40 then rows39 else rows40)) else (if point < 42 then rows41 else (if point < 43 then rows42 else [])))))) else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def fastCap (length : Nat) : Nat :=
  if length < 44 then (if length < 22 then (if length < 11 then (if length < 5 then (if length < 2 then (if length < 1 then 0 else 1) else (if length < 3 then 2 else 3)) else (if length < 8 then (if length < 6 then 4 else 5) else (if length < 9 then 6 else (if length < 10 then 7 else 8)))) else (if length < 16 then (if length < 13 then 8 else (if length < 14 then 9 else (if length < 15 then 9 else 10))) else (if length < 19 then (if length < 17 then 10 else 11) else (if length < 20 then 12 else (if length < 21 then 12 else 13))))) else (if length < 33 then (if length < 27 then (if length < 24 then (if length < 23 then 13 else 14) else (if length < 25 then 14 else 15)) else (if length < 30 then (if length < 28 then 16 else 17) else 18)) else (if length < 38 then (if length < 35 then (if length < 34 then 19 else 20) else (if length < 36 then 20 else (if length < 37 then 20 else 21))) else (if length < 41 then (if length < 39 then 21 else (if length < 40 then 21 else 22)) else (if length < 42 then 22 else (if length < 43 then 22 else 23)))))) else length

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem fastCap_values :
    (List.range 44).all (fun length =>
      decide (fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23] length)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23] length := by
  by_cases inside : length < 44
  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))
  · simp [fastCap, Capped.bound, inside]

end ForwardCap44
end FourTermInterval.Capped

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf000 : ForwardCapped.search fastCap rows 38 6 19 0 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf001 : ForwardCapped.search fastCap rows 37 7 51 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf002 : ForwardCapped.search fastCap rows 35 9 115 128 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf003 : ForwardCapped.search fastCap rows 35 9 371 5248 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf004 : ForwardCapped.search fastCap rows 37 7 11 0 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf005 : ForwardCapped.search fastCap rows 37 7 75 512 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf006 : ForwardCapped.search fastCap rows 37 7 43 128 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf007 : ForwardCapped.search fastCap rows 35 9 107 640 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf008 : ForwardCapped.search fastCap rows 33 11 363 640 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf009 : ForwardCapped.search fastCap rows 33 11 1387 37504 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf010 : ForwardCapped.search fastCap rows 36 8 27 0 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf011 : ForwardCapped.search fastCap rows 36 8 155 1024 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf012 : ForwardCapped.search fastCap rows 35 9 91 512 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf013 : ForwardCapped.search fastCap rows 35 9 347 5632 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf014 : ForwardCapped.search fastCap rows 35 9 219 1536 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf015 : ForwardCapped.search fastCap rows 30 14 475 5632 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf016 : ForwardCapped.search fastCap rows 30 14 8667 792064 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf017 : ForwardCapped.search fastCap rows 32 12 2523 103936 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf018 : ForwardCapped.search fastCap rows 34 10 59 192 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf019 : ForwardCapped.search fastCap rows 34 10 571 8384 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf020 : ForwardCapped.search fastCap rows 34 10 315 4288 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf021 : ForwardCapped.search fastCap rows 34 10 827 12480 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf022 : ForwardCapped.search fastCap rows 37 7 7 8 21 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf023 : ForwardCapped.search fastCap rows 36 8 71 8 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf024 : ForwardCapped.search fastCap rows 36 8 199 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf025 : ForwardCapped.search fastCap rows 36 8 39 8 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf026 : ForwardCapped.search fastCap rows 36 8 167 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf027 : ForwardCapped.search fastCap rows 35 9 103 8 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf028 : ForwardCapped.search fastCap rows 34 10 359 2056 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf029 : ForwardCapped.search fastCap rows 34 10 871 10248 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf030 : ForwardCapped.search fastCap rows 34 10 231 264 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf031 : ForwardCapped.search fastCap rows 34 10 743 10504 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf032 : ForwardCapped.search fastCap rows 36 8 23 72 20 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf033 : ForwardCapped.search fastCap rows 36 8 151 1096 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf034 : ForwardCapped.search fastCap rows 33 11 55 72 19 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf035 : ForwardCapped.search fastCap rows 33 11 1079 32840 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf036 : ForwardCapped.search fastCap rows 34 10 567 8264 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf037 : ForwardCapped.search fastCap rows 35 9 311 6216 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf038 : ForwardCapped.search fastCap rows 32 12 183 1096 18 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf039 : ForwardCapped.search fastCap rows 31 13 2231 1096 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf040 : ForwardCapped.search fastCap rows 31 13 6327 132168 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf041 : ForwardCapped.search fastCap rows 34 10 695 11336 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf042 : ForwardCapped.search fastCap rows 30 14 439 7240 17 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf043 : ForwardCapped.search fastCap rows 30 14 8631 531528 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf044 : ForwardCapped.search fastCap rows 28 16 951 15432 16 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf045 : ForwardCapped.search fastCap rows 28 16 33719 4209736 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejectedLeaf046 : ForwardCapped.search fastCap rows 29 15 17335 3685448 15 = false := by
  decide +kernel

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped.ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0000 : ForwardCapped.search fastCap rows 43 1 0 0 24 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0001 : ForwardCapped.search fastCap rows 42 2 1 0 23 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0002 : ForwardCapped.search fastCap rows 39 5 3 0 22 = false :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0003 : ForwardCapped.search fastCap rows 36 8 115 128 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 115) (banned := 128) (need := 18) rejectedLeaf002 rejectedLeaf003

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0004 : ForwardCapped.search fastCap rows 37 7 115 128 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 115) (banned := 128) (need := 18) (by decide +kernel) branch0003

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0005 : ForwardCapped.search fastCap rows 38 6 51 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 51) (banned := 0) (need := 19) rejectedLeaf001 branch0004

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0006 : ForwardCapped.search fastCap rows 39 5 19 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 5) (prior := 19) (banned := 0) (need := 20) rejectedLeaf000 branch0005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0007 : ForwardCapped.search fastCap rows 40 4 3 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 4) (prior := 3) (banned := 0) (need := 21) branch0002 branch0006

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0008 : ForwardCapped.search fastCap rows 38 6 11 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 11) (banned := 0) (need := 20) rejectedLeaf004 rejectedLeaf005

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0009 : ForwardCapped.search fastCap rows 34 10 363 640 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 363) (banned := 640) (need := 17) rejectedLeaf008 rejectedLeaf009

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0010 : ForwardCapped.search fastCap rows 35 9 363 640 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 363) (banned := 640) (need := 17) (by decide +kernel) branch0009

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0011 : ForwardCapped.search fastCap rows 36 8 107 640 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 107) (banned := 640) (need := 18) rejectedLeaf007 branch0010

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0012 : ForwardCapped.search fastCap rows 37 7 107 640 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 107) (banned := 640) (need := 18) (by decide +kernel) branch0011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0013 : ForwardCapped.search fastCap rows 38 6 43 128 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 43) (banned := 128) (need := 19) rejectedLeaf006 branch0012

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0014 : ForwardCapped.search fastCap rows 39 5 11 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 5) (prior := 11) (banned := 0) (need := 20) branch0008 branch0013

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0015 : ForwardCapped.search fastCap rows 37 7 27 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 27) (banned := 0) (need := 19) rejectedLeaf010 rejectedLeaf011

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0016 : ForwardCapped.search fastCap rows 36 8 91 512 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 91) (banned := 512) (need := 18) rejectedLeaf012 rejectedLeaf013

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0017 : ForwardCapped.search fastCap rows 31 13 475 5632 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 30) (point := 13) (prior := 475) (banned := 5632) (need := 16) rejectedLeaf015 rejectedLeaf016

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0018 : ForwardCapped.search fastCap rows 32 12 475 5632 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 12) (prior := 475) (banned := 5632) (need := 16) (by decide +kernel) branch0017

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0019 : ForwardCapped.search fastCap rows 33 11 475 5632 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 11) (prior := 475) (banned := 5632) (need := 16) branch0018 rejectedLeaf017

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0020 : ForwardCapped.search fastCap rows 34 10 475 5632 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 475) (banned := 5632) (need := 16) (by decide +kernel) branch0019

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0021 : ForwardCapped.search fastCap rows 35 9 475 5632 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 475) (banned := 5632) (need := 16) (by decide +kernel) branch0020

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0022 : ForwardCapped.search fastCap rows 36 8 219 1536 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 219) (banned := 1536) (need := 17) rejectedLeaf014 branch0021

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0023 : ForwardCapped.search fastCap rows 37 7 91 512 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 91) (banned := 512) (need := 18) branch0016 branch0022

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0024 : ForwardCapped.search fastCap rows 38 6 27 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 27) (banned := 0) (need := 19) branch0015 branch0023

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0025 : ForwardCapped.search fastCap rows 35 9 59 192 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 59) (banned := 192) (need := 18) rejectedLeaf018 rejectedLeaf019

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0026 : ForwardCapped.search fastCap rows 35 9 315 4288 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 315) (banned := 4288) (need := 17) rejectedLeaf020 rejectedLeaf021

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0027 : ForwardCapped.search fastCap rows 36 8 59 192 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 59) (banned := 192) (need := 18) branch0025 branch0026

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0028 : ForwardCapped.search fastCap rows 37 7 59 192 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 59) (banned := 192) (need := 18) (by decide +kernel) branch0027

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0029 : ForwardCapped.search fastCap rows 38 6 59 192 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 59) (banned := 192) (need := 18) (by decide +kernel) branch0028

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0030 : ForwardCapped.search fastCap rows 39 5 27 0 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 5) (prior := 27) (banned := 0) (need := 19) branch0024 branch0029

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0031 : ForwardCapped.search fastCap rows 40 4 11 0 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 4) (prior := 11) (banned := 0) (need := 20) branch0014 branch0030

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0032 : ForwardCapped.search fastCap rows 41 3 3 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 40) (point := 3) (prior := 3) (banned := 0) (need := 21) branch0007 branch0031

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0033 : ForwardCapped.search fastCap rows 37 7 71 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 71) (banned := 8) (need := 19) rejectedLeaf023 rejectedLeaf024

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0034 : ForwardCapped.search fastCap rows 38 6 7 8 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 7) (banned := 8) (need := 20) rejectedLeaf022 branch0033

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0035 : ForwardCapped.search fastCap rows 37 7 39 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 39) (banned := 8) (need := 19) rejectedLeaf025 rejectedLeaf026

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0036 : ForwardCapped.search fastCap rows 35 9 359 2056 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 359) (banned := 2056) (need := 17) rejectedLeaf028 rejectedLeaf029

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0037 : ForwardCapped.search fastCap rows 36 8 103 8 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 103) (banned := 8) (need := 18) rejectedLeaf027 branch0036

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0038 : ForwardCapped.search fastCap rows 35 9 231 264 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 231) (banned := 264) (need := 17) rejectedLeaf030 rejectedLeaf031

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0039 : ForwardCapped.search fastCap rows 36 8 231 264 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 231) (banned := 264) (need := 17) (by decide +kernel) branch0038

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0040 : ForwardCapped.search fastCap rows 37 7 103 8 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 103) (banned := 8) (need := 18) branch0037 branch0039

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0041 : ForwardCapped.search fastCap rows 38 6 39 8 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 39) (banned := 8) (need := 19) branch0035 branch0040

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0042 : ForwardCapped.search fastCap rows 39 5 7 8 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 5) (prior := 7) (banned := 8) (need := 20) branch0034 branch0041

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0043 : ForwardCapped.search fastCap rows 37 7 23 72 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 23) (banned := 72) (need := 19) rejectedLeaf032 rejectedLeaf033

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0044 : ForwardCapped.search fastCap rows 38 6 23 72 20 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 23) (banned := 72) (need := 19) (by decide +kernel) branch0043

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0045 : ForwardCapped.search fastCap rows 34 10 55 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 55) (banned := 72) (need := 18) rejectedLeaf034 rejectedLeaf035

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0046 : ForwardCapped.search fastCap rows 35 9 55 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 55) (banned := 72) (need := 18) branch0045 rejectedLeaf036

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0047 : ForwardCapped.search fastCap rows 36 8 55 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 55) (banned := 72) (need := 18) branch0046 rejectedLeaf037

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0048 : ForwardCapped.search fastCap rows 32 12 2231 1096 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 31) (point := 12) (prior := 2231) (banned := 1096) (need := 16) rejectedLeaf039 rejectedLeaf040

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0049 : ForwardCapped.search fastCap rows 33 11 183 1096 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 32) (point := 11) (prior := 183) (banned := 1096) (need := 17) rejectedLeaf038 branch0048

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0050 : ForwardCapped.search fastCap rows 34 10 183 1096 18 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 183) (banned := 1096) (need := 17) (by decide +kernel) branch0049

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0051 : ForwardCapped.search fastCap rows 35 9 183 1096 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 183) (banned := 1096) (need := 17) branch0050 rejectedLeaf041

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0052 : ForwardCapped.search fastCap rows 31 13 439 7240 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 30) (point := 13) (prior := 439) (banned := 7240) (need := 16) rejectedLeaf042 rejectedLeaf043

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0053 : ForwardCapped.search fastCap rows 32 12 439 7240 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 12) (prior := 439) (banned := 7240) (need := 16) (by decide +kernel) branch0052

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0054 : ForwardCapped.search fastCap rows 33 11 439 7240 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 11) (prior := 439) (banned := 7240) (need := 16) (by decide +kernel) branch0053

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0055 : ForwardCapped.search fastCap rows 34 10 439 7240 17 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 439) (banned := 7240) (need := 16) (by decide +kernel) branch0054

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0056 : ForwardCapped.search fastCap rows 29 15 951 15432 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 28) (point := 15) (prior := 951) (banned := 15432) (need := 15) rejectedLeaf044 rejectedLeaf045

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0057 : ForwardCapped.search fastCap rows 30 14 951 15432 16 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 29) (point := 14) (prior := 951) (banned := 15432) (need := 15) branch0056 rejectedLeaf046

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0058 : ForwardCapped.search fastCap rows 31 13 951 15432 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 30) (point := 13) (prior := 951) (banned := 15432) (need := 15) (by decide +kernel) branch0057

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0059 : ForwardCapped.search fastCap rows 32 12 951 15432 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 31) (point := 12) (prior := 951) (banned := 15432) (need := 15) (by decide +kernel) branch0058

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0060 : ForwardCapped.search fastCap rows 33 11 951 15432 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 32) (point := 11) (prior := 951) (banned := 15432) (need := 15) (by decide +kernel) branch0059

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0061 : ForwardCapped.search fastCap rows 34 10 951 15432 16 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 33) (point := 10) (prior := 951) (banned := 15432) (need := 15) (by decide +kernel) branch0060

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0062 : ForwardCapped.search fastCap rows 35 9 439 7240 17 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 34) (point := 9) (prior := 439) (banned := 7240) (need := 16) branch0055 branch0061

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0063 : ForwardCapped.search fastCap rows 36 8 183 1096 18 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 35) (point := 8) (prior := 183) (banned := 1096) (need := 17) branch0051 branch0062

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0064 : ForwardCapped.search fastCap rows 37 7 55 72 19 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 36) (point := 7) (prior := 55) (banned := 72) (need := 18) branch0047 branch0063

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0065 : ForwardCapped.search fastCap rows 38 6 55 72 19 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 37) (point := 6) (prior := 55) (banned := 72) (need := 18) (by decide +kernel) branch0064

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0066 : ForwardCapped.search fastCap rows 39 5 23 72 20 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 38) (point := 5) (prior := 23) (banned := 72) (need := 19) branch0044 branch0065

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0067 : ForwardCapped.search fastCap rows 40 4 7 8 21 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 39) (point := 4) (prior := 7) (banned := 8) (need := 20) branch0042 branch0066

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0068 : ForwardCapped.search fastCap rows 41 3 7 8 21 = false :=
  ForwardCapped.reject_blocked (cap := fastCap) (table := rows) (left := 40) (point := 3) (prior := 7) (banned := 8) (need := 20) (by decide +kernel) branch0067

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0069 : ForwardCapped.search fastCap rows 42 2 3 0 22 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 41) (point := 2) (prior := 3) (banned := 0) (need := 21) branch0032 branch0068

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0070 : ForwardCapped.search fastCap rows 43 1 1 0 23 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 42) (point := 1) (prior := 1) (banned := 0) (need := 22) branch0001 branch0069

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem branch0071 : ForwardCapped.search fastCap rows 44 0 0 0 24 = false :=
  ForwardCapped.reject_split (cap := fastCap) (table := rows) (left := 43) (point := 0) (prior := 0) (banned := 0) (need := 23) branch0000 branch0070

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rejected : ForwardCapped.search fastCap rows 44 0 0 0 24 = false := branch0071

end FourTermInterval.Capped.ForwardCap44

namespace FourTermInterval.Capped

namespace ForwardCap44

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 44) : count selection 0 44 ≤ 23 := by
  apply ForwardCapped.upper ForwardCap43.all rows ?_ selection free
  rw [← funext fastCap_eq]
  exact rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23] := extend ForwardCap43.all upper_bound

end ForwardCap44
end FourTermInterval.Capped

namespace FourTermInterval.Capped

namespace ForwardCap45

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem upper_bound (selection : Nat → Bool) (free : Free selection 45) : count selection 0 45 ≤ 24 :=
  next ForwardCap44.all (by decide +kernel) selection free

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem all : CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24] := extend ForwardCap44.all upper_bound

end ForwardCap45
end FourTermInterval.Capped

end OMA.Erdos142Physical

open OMA.Erdos142Physical.FourTermInterval OMA.Erdos142Physical.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro T inside free
  let s := selected T
  obtain ⟨left,right⟩ := half_counts inside
  have legal : Free s 90 := selected_free free 90
  have both (t : Nat → Bool) (ok : Free t 90) : count t 0 45 ≤ 24 :=
    OMA.Erdos142Physical.FourTermInterval.Capped.ForwardCap45.upper_bound t (fun a d hd bound => ok a d hd (by omega))
  have lc := both s legal
  have rc := both (backwards s) (backwards_free legal)
  have swap : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
  rw [swap] at rc
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  exact max_le (left ▸ lc) (right ▸ rc)
