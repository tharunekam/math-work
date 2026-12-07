import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
A fixed parity on the 45-site board leaves 22 or 23 moving sites. Each
positive-step physical progression with all fixed sites present requires
an omission among its moving sites. A leaf packs disjoint such rows. An
internal instruction tests every possible omission from one row.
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

namespace OMA.Erdos142Parity45

open OMA.Erdos142Physical.FourTermInterval

def sites (code : Nat) : List Nat :=
  let a := code / 16
  let d := code % 16
  [a, a+d, a+2*d, a+3*d]

def legal (code : Nat) : Bool :=
  decide (0 < code%16 ∧ code/16 + 3*(code%16) < 45)

def residual (fixed : Finset Nat) (code : Nat) : List Nat :=
  (sites code).filter (fun i => decide (i ∉ fixed))

theorem omission {s : Nat → Bool} (free : Free s 45) {fixed chosen : Finset Nat}
    (left : ∀ i ∈ fixed, s i = true) (right : ∀ i ∈ chosen, s i = true)
    {code : Nat} (ok : legal code = true) :
    ∃ i ∈ residual fixed code, i ∉ chosen := by
  by_contra! none
  have on (i : Nat) (member : i ∈ sites code) : s i = true := by
    by_cases known : i ∈ fixed
    · exact left i known
    · apply right i
      apply none i
      exact List.mem_filter.mpr ⟨member, decide_eq_true known⟩
  obtain ⟨positive, inside⟩ := of_decide_eq_true ok
  exact free (code/16) (code%16) positive inside
    (on _ (by simp [sites])) (on _ (by simp [sites]))
    (on _ (by simp [sites])) (on _ (by simp [sites]))

/-- The low ten bits encode a physical start and step. Rows used by the
packing are removed from the available set before checking the next row. -/
def packing (fixed : Finset Nat) : Nat → Nat → Finset Nat → Nat
  | 0, _, available => available.card
  | fuel+1, word, available =>
    if word = 0 then available.card else
      let code := word%1024
      let row := (residual fixed code).toFinset
      if legal code && decide (row ⊆ available) then
        (row.card - 1) + packing fixed fuel (word/1024) (available \ row)
      else available.card

theorem packing_sound {s : Nat → Bool} (free : Free s 45) {fixed : Finset Nat}
    (left : ∀ i ∈ fixed, s i = true) (fuel word : Nat) (available chosen : Finset Nat)
    (inside : chosen ⊆ available) (right : ∀ i ∈ chosen, s i = true) :
    chosen.card ≤ packing fixed fuel word available := by
  induction fuel generalizing word available chosen with
  | zero => exact Finset.card_le_card inside
  | succ fuel ih =>
    let code := word%1024
    let row := (residual fixed code).toFinset
    by_cases done_ : word = 0
    · simpa only [packing, if_pos done_] using Finset.card_le_card inside
    · change chosen.card ≤ (if word = 0 then available.card else
        if legal code && decide (row ⊆ available) then
          (row.card-1) + packing fixed fuel (word/1024) (available \ row) else available.card)
      rw [if_neg done_]
      by_cases usable : (legal code && decide (row ⊆ available)) = true
      · rw [if_pos usable]
        obtain ⟨site, listed, absent⟩ := omission free left right (Bool.and_eq_true_iff.mp usable).1
        have member : site ∈ row := List.mem_toFinset.mpr listed
        have smaller : chosen ∩ row ⊆ row.erase site := by
          intro i hi
          have both := Finset.mem_inter.mp hi
          exact Finset.mem_erase.mpr ⟨fun equal => absent (equal ▸ both.1), both.2⟩
        have loss := Finset.card_le_card smaller
        rw [Finset.card_erase_of_mem member] at loss
        have remainder : chosen \ row ⊆ available \ row := by
          intro i hi
          have h := Finset.mem_sdiff.mp hi
          exact Finset.mem_sdiff.mpr ⟨inside h.1, h.2⟩
        have tail := ih (word/1024) (available \ row) (chosen \ row) remainder
          (fun i h => right i (Finset.mem_sdiff.mp h).1)
        have sum := Finset.card_inter_add_card_sdiff chosen row
        omega
      · rw [if_neg usable]
        exact Finset.card_le_card inside

/-- Internal nodes store a ten-bit progression code followed by one
eight-bit child index per residual site, in increasing physical order. -/
def check (fixed : Finset Nat) (program : Array Nat) (bound : Nat) :
    Nat → Nat → Finset Nat → Bool
  | 0, _, available => decide (available.card ≤ bound)
  | fuel+1, index, available =>
    let word := program[index]?.getD 0
    if word%2 = 0 then decide (packing fixed 23 (word/2) available ≤ bound)
    else
      let code := (word/2)%1024
      let row := residual fixed code
      legal code && row.all (fun i => check fixed program bound fuel
        ((word / (2048 * 256^(row.idxOf i))) % 256) (available.erase i))

theorem check_sound {s : Nat → Bool} (free : Free s 45) {fixed : Finset Nat}
    (left : ∀ i ∈ fixed, s i = true) (program : Array Nat) (bound fuel index : Nat)
    (available chosen : Finset Nat) (inside : chosen ⊆ available)
    (right : ∀ i ∈ chosen, s i = true)
    (passed : check fixed program bound fuel index available = true) : chosen.card ≤ bound := by
  induction fuel generalizing index available with
  | zero => exact (Finset.card_le_card inside).trans (of_decide_eq_true passed)
  | succ fuel ih =>
    let word := program[index]?.getD 0
    let code := (word/2)%1024
    let row := residual fixed code
    change (if word%2 = 0 then decide (packing fixed 23 (word/2) available ≤ bound) else
      legal code && row.all (fun i => check fixed program bound fuel
        ((word / (2048 * 256^(row.idxOf i))) % 256) (available.erase i))) = true at passed
    by_cases leaf : word%2 = 0
    · rw [if_pos leaf] at passed
      exact (packing_sound free left 23 (word/2) available chosen inside right).trans
        (of_decide_eq_true passed)
    · rw [if_neg leaf, Bool.and_eq_true] at passed
      obtain ⟨site, member, absent⟩ := omission free left right passed.1
      have smaller : chosen ⊆ available.erase site := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun equal => absent (equal ▸ hi), inside hi⟩
      exact ih _ (available.erase site) smaller (List.all_eq_true.mp passed.2 site member)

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


/-- Little-endian encoding of a translated binary selection. -/
def mask (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + 2 * mask s (i+1) n

theorem mask_testBit (s : Nat → Bool) (i n j : Nat) (hj : j < n) :
    (mask s i n).testBit j = s (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases e : s i <;> simp [mask, e, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, mask]
      have eq : ((if s i = true then 1 else 0) + 2 * mask s (i+1) n)/2 = mask s (i+1) n := by
        split <;> omega
      rw [eq, ih (i+1) j (by omega)]
      congr 1
      omega


def part (s : Nat → Bool) (b i : Nat) : Bool := s (2*i+b)

/-- On an interval starting at 2i and containing 2n positions, the two residue
counts add to the original count. -/
theorem count_split (s : Nat → Bool) (i n : Nat) :
    count s (2*i) (2*n) = count (part s 0) i n + count (part s 1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (if s (2*i) then 1 else 0) + ((if s (2*i+1) then 1 else 0) +
      count s (2*i+1+1) (2*n)) = ((if s (2*i) then 1 else 0) + count (part s 0) (i+1) n) +
      ((if s (2*i+1) then 1 else 0) + count (part s 1) (i+1) n)
    rw [show 2*i+1+1 = 2*(i+1) by omega, ih (i+1)]
    omega


/-- Concatenate two Boolean truth tables, keeping exactly k entries of the first. -/
def append (lo hi k : Nat) : Nat := (lo % 2^k) ||| (hi <<< k)

theorem append_get (lo hi k i : Nat) :
    (append lo hi k).testBit i = if i < k then lo.testBit i else hi.testBit (i-k) := by
  by_cases h : i < k
  · have ge : ¬ i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]
  · have ge : i ≥ k := by omega
    simp [append, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, ge]

/-- Column j, as an integer bitset, for all binary words of width n in numerical order. -/
def column : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
      if j = n then append 0 (2^(2^n)-1) (2^n)
      else let c := column n j; append c c (2^n)

private theorem remove_top_bit {n i j : Nat} (lo : 2^n ≤ i) (hi : i < 2^(n+1))
    (lowerIndex : j < n) : i.testBit j = (i-2^n).testBit j := by
  have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
  have small : i-2^n < 2^n := by omega
  have word : i = (i - 2^n) ||| 2^n := by
    rw [Nat.or_two_pow_eq_add_of_lt small]
    omega
  have diff : n ≠ j := by omega
  have bit := congrArg (fun m : Nat => m.testBit j) word
  simpa only [Nat.testBit_or, Nat.testBit_two_pow, diff, decide_false, Bool.or_false] using bit

theorem column_get (n j i : Nat) (hj : j < n) (inside : i < 2^n) :
    (column n j).testBit i = i.testBit j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    by_cases top : j = n
    · subst j
      rw [column, if_pos rfl, append_get]
      by_cases low : i < 2^n
      · simp [low, Nat.testBit_lt_two_pow low]
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        simp [low, Nat.testBit_two_pow_sub_one, upper,
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge inside]
    · have hj' : j < n := by omega
      rw [column, if_neg top, append_get]
      by_cases low : i < 2^n
      · simpa only [if_pos low] using ih j i hj' low
      · have ge : 2^n ≤ i := by omega
        have eq : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
        have upper : i-2^n < 2^n := by omega
        rw [if_neg low, ih j _ hj' upper, remove_top_bit ge inside hj']

/-- Add a Boolean column to all candidate populations simultaneously. Each
list entry is the same binary digit across the entire set of candidates. -/
def increment (c : Nat) : List Nat → List Nat
  | [] => [c]
  | x :: xs => (x ^^^ c) :: increment (x &&& c) xs

def value (i : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x.testBit i then 1 else 0) + 2*value i xs

theorem value_increment (i c : Nat) (xs : List Nat) :
    value i (increment c xs) = value i xs + (if c.testBit i then 1 else 0) := by
  induction xs generalizing c with
  | nil => simp [increment, value]
  | cons x xs ih =>
    simp only [increment, value, ih, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases c.testBit i <;> simp <;> omega

def populations : List Nat → List Nat
  | [] => []
  | c :: cs => increment c (populations cs)

theorem population_at (i : Nat) (cs : List Nat) :
    value i (populations cs) = cs.countP (fun c => c.testBit i) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [populations, value_increment, ih, List.countP_cons]


/-- Retain precisely the population k within a set of candidate entries. -/
def select (domain : Nat) : List Nat → Nat → Nat
  | [], k => if k = 0 then domain else 0
  | x :: xs, k =>
      let tail := select domain xs (k / 2)
      if k % 2 = 1 then tail &&& x else tail ^^^ (tail &&& x)

theorem select_keeps {domain entry : Nat} (member : domain.testBit entry = true)
    (digits : List Nat) (k : Nat) (eq : value entry digits = k) :
    (select domain digits k).testBit entry = true := by
  induction digits generalizing k with
  | nil =>
    have : k = 0 := eq.symm
    simpa [select, this] using member
  | cons x xs ih =>
    cases h : x.testBit entry
    · have kv : 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 ≠ 1 := by omega
      simp [select, parity, Nat.testBit_xor, Nat.testBit_and, ih _ cut, h]
    · have kv : 1 + 2 * value entry xs = k := by simpa [value, h] using eq
      have cut : value entry xs = k / 2 := by omega
      have parity : k % 2 = 1 := by omega
      simp [select, parity, Nat.testBit_and, ih _ cut, h]

theorem mask_bounded (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => simp [mask]
  | succ n ih =>
    have smaller := ih (a+1)
    rw [Nat.pow_succ]
    cases head : s a <;> simp [mask, head] <;> omega

theorem column_agrees (s : Nat → Bool) (n j : Nat) (hj : j < n) :
    (column n j).testBit (mask s 0 n) = s j := by
  rw [column_get _ _ _ hj (mask_bounded _ _ _)]
  simpa only [Nat.zero_add] using mask_testBit s 0 n j hj

private theorem count_columns (s : Nat → Bool) (n a b : Nat) (room : a+b ≤ n) :
    ((List.range' a b).map (column n)).countP (fun c => c.testBit (mask s 0 n)) = count s a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have here : a < n := by omega
    have rest := ih (a+1) (by omega)
    simp only [List.range'_succ, List.map_cons, List.countP_cons, count, rest, column_agrees s n a here]
    omega

def legalAP (n : Nat) (r : Nat × Nat) : Bool := decide (0 < r.2 ∧ r.1+3*r.2 < n)

def blockers (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,d) :: rs =>
      (((column n a &&& column n (a+d)) &&& column n (a+2*d)) &&& column n (a+3*d))
        ||| blockers n rs

theorem valid_rows_clear {s : Nat → Bool} {n : Nat} (hf : Free s n) (rs : List (Nat × Nat))
    (legal : ∀ r ∈ rs, legalAP n r = true) : (blockers n rs).testBit (mask s 0 n) = false := by
  induction rs with
  | nil => simp [blockers]
  | cons r rs ih =>
    rcases r with ⟨a,d⟩
    have tail := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    obtain ⟨pos, last⟩ := of_decide_eq_true (legal (a,d) (by simp))
    simp only [blockers, Nat.testBit_or, Nat.testBit_and, tail, Bool.or_false,
      column_agrees s n a (by omega), column_agrees s n (a+d) (by omega),
      column_agrees s n (a+2*d) (by omega), column_agrees s n (a+3*d) last]
    apply Bool.eq_false_iff.mpr
    intro all
    obtain ⟨⟨⟨p,q⟩,r⟩,t⟩ := by simpa only [Bool.and_eq_true] using all
    exact hf a d pos last p q r t

def apRows (n : Nat) :=
  ((List.range n).flatMap (fun a => (List.range n).map (fun d => (a,d)))).filter (legalAP n)

def validMasks (n k : Nat) : Nat :=
  let domain := 2^(2^n)-1
  let counts := populations ((List.range' 0 n).map (column n))
  let selected := select domain counts k
  selected ^^^ (selected &&& blockers n (apRows n))

theorem valid_member {s : Nat → Bool} {n k : Nat} (hf : Free s n) (counted : count s 0 n = k) :
    (validMasks n k).testBit (mask s 0 n) = true := by
  have dom : (2^(2^n)-1).testBit (mask s 0 n) = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using mask_bounded s 0 n
  have cardinal := (population_at (mask s 0 n) ((List.range' 0 n).map (column n))).trans
    ((count_columns s n 0 n (by omega)).trans counted)
  have selected := select_keeps dom _ k cardinal
  have clear := valid_rows_clear hf (apRows n) (fun _ h => (List.mem_filter.mp h).2)
  simp [validMasks, Nat.testBit_xor, Nat.testBit_and, selected, clear]


theorem restricted {s : Nat → Bool} (free : Free s 45) (p n : Nat)
    (fits : ∀ j < n, 2*j+p < 45) : Free (part s p) n := by
  intro a d pos last h0 h1 h2 h3
  have room := fits _ last
  unfold part at h0 h1 h2 h3
  apply free (2*a+p) (2*d) (by omega) (by omega) h0
  · rwa [show 2*a+p+2*d = 2*(a+d)+p by omega]
  · rwa [show 2*a+p+2*(2*d) = 2*(a+2*d)+p by omega]
  · rwa [show 2*a+p+3*(2*d) = 2*(a+3*d)+p by omega]

theorem count_halves (s : Nat → Bool) :
    count s 0 45 = count (part s 0) 0 23 + count (part s 1) 0 22 := by
  have even : count s 0 44 = count (part s 0) 0 22 + count (part s 1) 0 22 :=
    count_split s 0 22
  have total := count_append s 0 44 1
  change count s 0 45 = count s 0 44 + ((if s 44 then 1 else 0) + 0) at total
  have added := count_append (part s 0) 0 22 1
  change count (part s 0) 0 23 = count (part s 0) 0 22 + ((if s 44 then 1 else 0) + 0) at added
  omega

def fixedSites (p w : Nat) :=
  (Finset.range 45).filter (fun i => i%2 = p ∧ w.testBit (i/2) = true)

def movingSites (p : Nat) := (Finset.range 45).filter (fun i => i%2 ≠ p)

def marked (s : Nat → Bool) (p start : Nat) : Nat → Finset Nat
  | 0 => ∅
  | n+1 =>
    if s (2*start+p) then insert (2*start+p) (marked s p (start+1) n)
    else marked s p (start+1) n

theorem marked_mem {s : Nat → Bool} {p x : Nat} (start n : Nat)
    (mem : x ∈ marked s p start n) :
    ∃ j, start ≤ j ∧ j < start+n ∧ x = 2*j+p ∧ s x = true := by
  induction n generalizing start with
  | zero => simp [marked] at mem
  | succ n ih =>
    cases on : s (2*start+p) with
    | false =>
      have h := ih (start+1) (by simpa only [marked,on,Bool.false_eq_true,if_false] using mem)
      obtain ⟨j,lo,hi,eq,selected⟩ := h
      exact ⟨j, by omega, by omega, eq, selected⟩
    | true =>
      simp only [marked,on,if_true,Finset.mem_insert] at mem
      rcases mem with eq | tail
      · exact ⟨start, Nat.le_refl _, by omega, eq, eq.symm ▸ on⟩
      · obtain ⟨j,lo,hi,eq,selected⟩ := ih (start+1) tail
        exact ⟨j, by omega, by omega, eq, selected⟩

theorem marked_card (s : Nat → Bool) (p start n : Nat) :
    (marked s p start n).card = count (part s p) start n := by
  induction n generalizing start with
  | zero => simp [marked,count]
  | succ n ih =>
    have fresh : 2*start+p ∉ marked s p (start+1) n := by
      intro bad
      obtain ⟨j,lo,_,eq,_⟩ := marked_mem (start+1) n bad
      omega
    change (if s (2*start+p) then insert (2*start+p) (marked s p (start+1) n)
      else marked s p (start+1) n).card =
      (if s (2*start+p) then 1 else 0) + count (part s p) (start+1) n
    by_cases on : s (2*start+p) = true
    · simp only [if_pos on, Finset.card_insert_of_notMem fresh]
      exact (congrArg (fun k : Nat => k+1) (ih (start+1))).trans (Nat.add_comm _ 1)
    · simpa only [if_neg on, Nat.zero_add] using ih (start+1)

structure Profile where
  word : Nat
  program : Array Nat

def Profile.accepts (p b : Nat) (r : Profile) : Bool :=
  check (fixedSites p r.word) r.program b 10 (r.program.size-1) (movingSites p)

theorem profile_bound {s : Nat → Bool} (free : Free s 45) {p bound : Nat} (parity : p ≤ 1)
    {r : Profile} (actual : mask (part s p) 0 (23-p) = r.word)
    (accepted : r.accepts p bound = true) : count (part s (1-p)) 0 (22+p) ≤ bound := by
  have anchored (x : Nat) (mem : x ∈ fixedSites p r.word) : s x = true := by
    have h := Finset.mem_filter.mp mem
    have inside := Finset.mem_range.mp h.1
    obtain ⟨lane, bit⟩ := h.2
    have j : x/2 < 23-p := by omega
    have eq := mask_testBit (part s p) 0 (23-p) (x/2) j
    rw [actual, Nat.zero_add] at eq
    change r.word.testBit (x/2) = s (2*(x/2)+p) at eq
    rw [show 2*(x/2)+p = x by omega] at eq
    exact eq.symm.trans bit
  let chosen := marked s (1-p) 0 (22+p)
  have included : chosen ⊆ movingSites p := by
    intro x member
    obtain ⟨j,_,upper,site,_⟩ := marked_mem 0 (22+p) member
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have selected (x : Nat) (member : x ∈ chosen) : s x = true := by
    obtain ⟨_,_,_,_,on⟩ := marked_mem 0 (22+p) member
    exact on
  rw [← marked_card]
  exact check_sound free anchored r.program bound 10 (r.program.size-1) (movingSites p)
    chosen included selected accepted

namespace SparseEnumeration

/-- A finite bitset supported at positions greater than or equal to its offset. -/
structure Piece where
  offset : Nat
  bits : Nat

def Piece.merge (a b : Piece) : Piece :=
  if a.offset ≤ b.offset then ⟨a.offset, a.bits ||| (b.bits <<< (b.offset-a.offset))⟩
  else ⟨b.offset, b.bits ||| (a.bits <<< (a.offset-b.offset))⟩

def Supported (ws : List Nat) (a : Piece) : Prop :=
  ∀ j, a.bits.testBit j = true → a.offset+j ∈ ws

theorem merge_supported {ws : List Nat} {a b : Piece} (ha : Supported ws a) (hb : Supported ws b) :
    Supported ws (a.merge b) := by
  intro j h
  have aux (x y : Piece) (hx : Supported ws x) (hy : Supported ws y) (order : x.offset ≤ y.offset)
      (hit : (x.bits ||| (y.bits <<< (y.offset-x.offset))).testBit j = true) : x.offset+j ∈ ws := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | shifted
    · exact hx _ first
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at shifted
      have point := hy _ shifted.2
      rwa [show y.offset+(j-(y.offset-x.offset)) = x.offset+j by omega] at point
  by_cases order : a.offset ≤ b.offset
  · simp only [Piece.merge,if_pos order] at h ⊢
    exact aux a b ha hb order h
  · simp only [Piece.merge,if_neg order] at h ⊢
    exact aux b a hb ha (by omega) h

def pairs : List Piece → List Piece
  | [] => []
  | [a] => [a]
  | a::b::rest => a.merge b :: pairs rest

theorem pairs_supported {ws : List Nat} : ∀ xs, (∀ x ∈ xs, Supported ws x) →
    ∀ x ∈ pairs xs, Supported ws x
  | [], _, x, h => by simp [pairs] at h
  | [a], hs, x, h => by simpa only [pairs] using hs x h
  | a::b::rest, hs, x, h => by
    simp only [pairs,List.mem_cons] at h
    rcases h with rfl | found
    · exact merge_supported (hs _ (by simp)) (hs _ (by simp))
    · exact pairs_supported rest (fun y hy => hs y (by simp [hy])) x found

def collect : Nat → List Piece → Piece
  | 0, _ => ⟨0,0⟩
  | _+1, [] => ⟨0,0⟩
  | _+1, [x] => x
  | fuel+1, a::b::rest => collect fuel (pairs (a::b::rest))

theorem collect_supported {ws : List Nat} : ∀ fuel xs, (∀ x ∈ xs, Supported ws x) →
    Supported ws (collect fuel xs) := by
  intro fuel
  induction fuel with
  | zero => intro xs _ j h; simp [collect] at h
  | succ fuel ih =>
    intro xs hs
    cases xs with
    | nil => intro j h; simp [collect] at h
    | cons a rest =>
      cases rest with
      | nil => exact hs a (by simp)
      | cons b rest => exact ih _ (pairs_supported _ hs)

def sparseListed (ws : List Nat) : Nat :=
  let p := collect ws.length (ws.map fun w => ⟨w,1⟩)
  p.bits <<< p.offset

theorem mem_of_sparse {w : Nat} (ws : List Nat) (hit : (sparseListed ws).testBit w = true) : w ∈ ws := by
  let xs : List Piece := ws.map fun u => ⟨u,1⟩
  let p := collect ws.length xs
  have safe : Supported ws p := collect_supported _ _ (by
    intro x hx
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hx
    intro j bit
    change (1 : Nat).testBit j = true at bit
    have atZero : (0 : Nat) = j := by
      rw [show (1 : Nat) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      omega
    subst j
    simpa using mem)
  change (p.bits <<< p.offset).testBit w = true at hit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  have mem := safe _ hit.2
  rwa [show p.offset+(w-p.offset)=w by omega] at mem

end SparseEnumeration

def Family (p b : Nat) (rows : List Profile) : Prop :=
  ∀ r ∈ rows, r.accepts p b = true

theorem appendFamilies {p b : Nat} {xs ys : List Profile} (l : Family p b xs) (r : Family p b ys) :
    Family p b (xs ++ ys) := by
  intro x member
  rcases List.mem_append.mp member with a | a
  · exact l x a
  · exact r x a

theorem family_bound {s : Nat → Bool} (free : Free s 45) (p k b : Nat) (parity : p ≤ 1)
    (rows : List Profile) (complete : validMasks (23-p) k = SparseEnumeration.sparseListed (rows.map Profile.word))
    (safe : Family p b rows) (size : count (part s p) 0 (23-p) = k) :
    count (part s (1-p)) 0 (22+p) ≤ b := by
  have sub := restricted free p (23-p) (fun j inside => by omega)
  have hit := valid_member sub size
  rw [complete] at hit
  obtain ⟨r, mem, word⟩ := List.mem_map.mp (SparseEnumeration.mem_of_sparse _ hit)
  exact profile_bound free parity word.symm (safe r mem)

private def even13Part00 : List Profile := [
  ⟨1423543, #[0x14eb9b06ca95611916388022581a]⟩,
  ⟨1803191, #[0xf251a0e408b670ba730956f0802]⟩,
  ⟨1805115, #[0x16e518c2e8a0e2d9e300cc255802]⟩,
  ⟨1808951, #[0x10e24a2b00a4ea88e211c4600916]⟩,
  ⟨1808955, #[0x3a3009e68aa4e4090a28c4645802]⟩,
  ⟨1934263, #[0x48b2238f645c8270bc200956, 0x32ad9902459a320802e8956, 0x366418e32091602ba200956, 0x100887, 0x18010b]⟩,
  ⟨1936187, #[0xcabc283cc2808a255802, 0xe9bc283cc228a0255802, 0x8016f, 0x14693bc2839e3018a200956, 0x18110f, 0x51acaca9e213bc3308a200956, 0x282103]⟩,
  ⟨1942453, #[0x10a80903018f6f0c82028765583a]⟩,
  ⟨1947703, #[0x14ec185643c82b09564584638802]⟩,
  ⟨1947707, #[0x3c28a90e15ac3209024595628802]⟩,
  ⟨2574135, #[0x44213a021185b0987a09956, 0xa8085213c42a380309956, 0x80327, 0xc98e24285309c42a39e200956, 0x181147]⟩,
  ⟨2574139, #[0x51b2604a4b108d6168a255802, 0x490a0abe3108a21e85a35956, 0x8016f]⟩,
  ⟨2575927, #[0x26624902a0a2b1085b0982610ace]⟩,
  ⟨2575931, #[0x4ac61485a42c423595628802, 0x40a42f8c424285a3580228ace, 0x80267]⟩,
  ⟨2581815, #[0x326d0c42518e2168468995709802]⟩,
  ⟨2583607, #[0x2c66b8531085a0ca26558e309842]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part00Safe : Family 0 11 even13Part00 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part01 : List Profile := [
  ⟨2583611, #[0xd1ac60595216956898a206802, 0x4da671081616a265581a28802, 0x80343]⟩,
  ⟨2839399, #[0x5194e92b6a09b0b0195648842, 0x14692b8609b0b0195648842, 0x7a122c295610826e1c06, 0x488b62195701802c2b86, 0x181147, 0x2009f3, 0x2801e3]⟩,
  ⟨2847079, #[0x26b00ae2e18b61281a5580216922]⟩,
  ⟨2847083, #[0x26b00ae2e18e6488d62d9560085a]⟩,
  ⟨2847085, #[0x26af8ae22d942258265580635c06]⟩,
  ⟨2847086, #[0x26af8ae215826da922109563585a]⟩,
  ⟨2944279, #[0x2ae6981616937208b626802, 0x2a2af20916e2802, 0xa2c821191626802, 0x100853, 0x28a2d96b2091626802, 0x201b43, 0x7ab67188464581a26802, 0x30290f, 0x380383, 0xb1a62d9c621385a0684626802, 0x484287]⟩,
  ⟨2982839, #[0x10a22846da9c21ea4ef0c0609956]⟩,
  ⟨2991029, #[0x10a4188adaba202c06f187655826]⟩,
  ⟨2999143, #[0x186d99472084ee089a1088f01826]⟩,
  ⟨3001623, #[0x20624aae1385b208460089a, 0xab9a61684f208460089a, 0xaa1a61684e1180226c82, 0x100ba7, 0x180383, 0xd9a06ab8921385b2084626802, 0x282363]⟩,
  ⟨3001627, #[0x14aae4da0e16b8a69802358a2, 0x2824dc626985ae2802288d6, 0x28a32a0e33936168a2008d6, 0x100b67, 0x180363]⟩,
  ⟨3001629, #[0x362baa8a248cb208064589a0b882]⟩,
  ⟨3026157, #[0x182488eaaa8af098361dc42b3a8e]⟩,
  ⟨3038263, #[0x1f2b183215a82b3847208e21ba8e]⟩,
  ⟨3038267, #[0xd299b86408d6a0ace1580228a8e]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part01Safe : Family 0 11 even13Part01 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part02 : List Profile := [
  ⟨3040567, #[0x3262da86548e25a81a16912e2802]⟩,
  ⟨3042359, #[0x38652852a083206a8ee291238842]⟩,
  ⟨3042363, #[0xe1a829990244ace06a8e28802, 0x9894b109028981aa3b8a28802, 0x8010f]⟩,
  ⟨3044407, #[0x1ab8aae5482640a8ee2842, 0x9a847208e200ae216aae, 0x218420cc82b8aae40a8e, 0x100b43, 0x1801f3, 0x8994a9a81aa3aae38846e2802, 0x282387]⟩,
  ⟨3044411, #[0xd0ae25481a16902abb8a28802, 0x6f20ae2ab902e28a2a3832, 0x52852aba8e2895200b8a, 0xb8902ab8a200a8ee2952, 0x181287, 0x200b0b, 0x28014f]⟩,
  ⟨3258551, #[0x22ab9a6e24846ca896558e200ce2]⟩,
  ⟨3267127, #[0x382928e226aae0084654ce2, 0x38292802388561189a54ce2, 0x801e7, 0xbac2d8816158e21095226ce2, 0x1812c7]⟩,
  ⟨3353915, #[0x52828ce1394a9b91228c4600ce2]⟩,
  ⟨3360571, #[0x326328128090a3dc4602ce200c02]⟩,
  ⟨3368251, #[0xd08ca13b8639c03408d602802, 0xca5294700c4689ce228802, 0x136548e70095689ce202802, 0x100903, 0x180323]⟩,
  ⟨3368299, #[0x4ed08cb11c0200ce20284a, 0x14a138cb118022bce212c02, 0x80327, 0xc8a0a1394338c4612c0202802, 0x181147]⟩,
  ⟨3376055, #[0xf24288a41b6a02ba25580338c02]⟩,
  ⟨3378071, #[0x212f99c21184f008033880e, 0x1062482f1184204c0203ce2, 0x8010b, 0x68a2ae888b1184600ce30080e, 0x181207]⟩,
  ⟨3381815, #[0x10e24a2b00aa2938e211c4600916]⟩,
  ⟨3383735, #[0x394625a12e8903008420ece2, 0x3467091640bc210a120683a, 0x86d19c24084284bc33883a, 0x10080f, 0x18020f]⟩,
  ⟨3383771, #[0x2e6328a2f99c2ca8066381a0ed02]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part02Safe : Family 0 11 even13Part02 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part03 : List Profile := [
  ⟨3387611, #[0xb9aa6ca81a12be63184600d02, 0xa2319d241bc2ca99200c46, 0xb8992118c644d0200be6, 0xb89922891260d02f9802, 0x1810c3, 0x200b07, 0x2801cb]⟩,
  ⟨3388507, #[0x26aa9bc2b885631ce21284711802]⟩,
  ⟨3452359, #[0x262a196212bc64d89610a8a0ed02]⟩,
  ⟨3487927, #[0x10e53ac20384615c260088ab2d02]⟩,
  ⟨3507127, #[0x10a229063d80a00b6b38bc2ca956]⟩,
  ⟨3509143, #[0x1e89204bc6838460bb2b4080e, 0x10e26bc28388b388460080e, 0x1a226bc222802b28473880e, 0x10090b, 0x180207]⟩,
  ⟨3514807, #[0x519c2e88e2f184600d02cab6a, 0x689d2388468289af1b6a00b2a, 0x802e7]⟩,
  ⟨3515287, #[0x10a80ba2f1b2a0484625d020080e]⟩,
  ⟨3515317, #[0xb9b4a22912dabc65580a1d826, 0x5190638a0af1b2a1ed020283a, 0x8010b]⟩,
  ⟨3516183, #[0x226f0a42a28f6068122584740802]⟩,
  ⟨3516231, #[0xf096a1384a068aea2b6b40802, 0xf0b464984a23b6a2b81b40802, 0x80187]⟩,
  ⟨3516599, #[0xd9b4a4188a068022c95625b2a, 0x36609912558962c81a22876, 0xa9b9d200902b281a55b2a, 0x100907, 0x1803a3]⟩,
  ⟨3516823, #[0xf09d222b2a26846b281a0080e, 0x70bc206aca1184f40b2a0080e, 0x8010f]⟩,
  ⟨3516851, #[0x2e651a0a70bc611d02caaca38802]⟩,
  ⟨3517719, #[0x2ca1181a13802a2d02, 0x6aca5a802a2d02, 0x6a8a2596a00d02, 0x100a2b, 0x180227, 0x8284eb28474081aa2802, 0x2823c3, 0x9ab2a8b3893600846, 0x4eb2d0206a8a00846, 0x4039a7, 0x482a63, 0x50326f, 0x1a00d02b2a8a, 0x12940a8af1802, 0x68622b, 0x6aca5ad02a2802, 0x787053, 0x140a62a281a00aca, 0x14081aa296ab2802, 0x908853, 0x98826f, 0xacaa2d020696a, 0x14096a06aca44802, 0xb0aa07, 0xb81a6f, 0xc0a10f, 0x9884eb2a8a1181b40802, 0xd0226f, 0xd8ca87, 0xe05ba3]⟩,
  ⟨3550439, #[0x1aeaa8527194a2282709c4340842]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part03Safe : Family 0 11 even13Part03 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part04 : List Profile := [
  ⟨3550445, #[0xce4d9ee039662b83709c4340876]⟩,
  ⟨3550663, #[0x1a6829c205ace138f20ece310842]⟩,
  ⟨3557179, #[0x51852c9c46aba8e28a4a35802, 0x51812e18f6928d74080aab802, 0x80103]⟩,
  ⟨3561015, #[0x52a8e38aae1194e92b0a00c46, 0x21a2252c4204b0a11a4a00d02, 0x80243]⟩,
  ⟨3561019, #[0x4a43108530990ac98a340802, 0x34a8eab8d6c9852428a311802, 0x80223]⟩,
  ⟨3568695, #[0xc0a2709842ab90311826, 0x16b0211c26898e200c46, 0x80057, 0xa2195309aae00ae340902, 0x18126b, 0x53a6a6bae309aae3884600d02, 0x282387]⟩,
  ⟨3568699, #[0x14e9ace234ae233aae40c4628802]⟩,
  ⟨3572663, #[0x1462384e2680e1ec220283af9ce2]⟩,
  ⟨3574643, #[0xe66184e8198ab3c22f984600ce2]⟩,
  ⟨3574679, #[0x2066889a1ec2213be60e84603ce2]⟩,
  ⟨3575239, #[0x18a81982b380e058371093738842]⟩,
  ⟨3575495, #[0x6188e24bc6228f710d020d842, 0x7a89a588f622be70883610ce2, 0x8018b]⟩,
  ⟨3580343, #[0x70a6ecad0211a0a0684e1e83a, 0x2588644846f1a0a13d020e87a, 0x800f3]⟩,
  ⟨3581383, #[0x68970883740852038ae, 0x4d9823cc2214d020d8ae, 0x803e7, 0x3e61398200c221480f408ae, 0x181077, 0x1c8960684b40c224d8520e8ae, 0x2821c7]⟩,
  ⟨3588979, #[0x14649a0eab84ac9b62f1d0200846]⟩,
  ⟨3596659, #[0x5ac42e081ad984f4084a02802, 0x5ab2639bc6d091213d0202802, 0x80153]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part04Safe : Family 0 11 even13Part04 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part05 : List Profile := [
  ⟨3605431, #[0xf24288a119c21ebe65583b00ce2]⟩,
  ⟨3606247, #[0x126194288836f98f693d0300842]⟩,
  ⟨3606327, #[0x6bbe61484e55a0202c0338802, 0x5184e3dbe611c02009e255ce2, 0x800f3]⟩,
  ⟨3606331, #[0x3e6428f655c0338a0202802, 0x5242be655c0228ce278802, 0x8016f, 0x33be6138f655a0300ce202802, 0x181103]⟩,
  ⟨3606375, #[0x1263c9ae14be68095700ce20d842]⟩,
  ⟨3606382, #[0x8e619363d8cf11a021083700ce2]⟩,
  ⟨3607355, #[0x16e3d946f884e02a2a55c4200ce2]⟩,
  ⟨3607447, #[0x1dace8a8921182e13c433880e, 0x42a2af8ace2284600c433880e, 0x80207]⟩,
  ⟨3607451, #[0x16e6881280ace00be2038b310ce2]⟩,
  ⟨3607453, #[0x8e69a2a01acef880e2c82f10ce2]⟩,
  ⟨3607867, #[0x10252acef8946a08a28ac4200ce2]⟩,
  ⟨3607965, #[0x28e71ace30c42988630982e, 0x212f99c61e8830088b3882e, 0x800cb, 0x588a84892209c61e82f10ce2, 0x1810cf]⟩,
  ⟨3607993, #[0x1c23c816559464d8b20ec421ece2]⟩,
  ⟨3608119, #[0x1ae23be2b38e202a8310a2338802]⟩,
  ⟨3608123, #[0x10233be252acea0c4228a2338802]⟩,
  ⟨3608221, #[0x1271892058f69086293c434082e]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part05Safe : Family 0 11 even13Part05 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part06 : List Profile := [
  ⟨3610167, #[0x30ada88e38c0202a2340802, 0x1f253a4e11a4238c4340802, 0x80247, 0x7c94e38a4e11a4242c4200d02, 0x1811af]⟩,
  ⟨3610171, #[0x2464d8d214a4e88c42428a340802]⟩,
  ⟨3610230, #[0x1ae409863dbe288a4f108420dd02]⟩,
  ⟨3611191, #[0x1e624c268aac29ac423884600d02]⟩,
  ⟨3611195, #[0x1e66cc2640a2ab0a6b108a340802]⟩,
  ⟨3611291, #[0x3e293a2a1592a0384600d02, 0x246f985641a4e0b92a28d02, 0x8010f, 0x43aa3099b3108a24a90740802, 0x1812c3]⟩,
  ⟨3611703, #[0x1f224ace8ac4211a6238ac338802]⟩,
  ⟨3611707, #[0xf8c468a90215a6338ac228802, 0x34a2a4085711a6228ac200ce2, 0x8010f]⟩,
  ⟨3611833, #[0x1c6f8902728ce5582e28ce21dc42]⟩,
  ⟨3613111, #[0x25ae68291211d020688a1d83a, 0x4638b461d9c255a6e0ece2, 0xe10be2d188a70a133883a, 0x100be7, 0x180087]⟩,
  ⟨3614007, #[0x3e6d19026b8f255a6e02ce289802]⟩,
  ⟨3614055, #[0xa1b6a5284a488ae55c0200ce2, 0x1470993612a8ed195602802, 0x2868292300a13388ae0084a, 0x100943, 0x1803e7]⟩,
  ⟨3614903, #[0x3e60590e448862c9560ece222876]⟩,
  ⟨3615127, #[0x10ef89a710a128a84613ce20080e]⟩,
  ⟨3615155, #[0xb9be255912b280a81ce238802, 0x1655912389462cacb38802, 0x20ab9aca389464484738802, 0x100be3, 0x1801a3]⟩,
  ⟨3615799, #[0x6bc0311a261194a988e338802, 0x6ba871194a44a623884738802, 0x803e3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part06Safe : Family 0 11 even13Part06 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part07 : List Profile := [
  ⟨3615803, #[0x100902898cf11a6252ce228802, 0xa18ce40c4644a6252ce228802, 0x803e3]⟩,
  ⟨3616023, #[0x3e243a626bc464484f388463c802]⟩,
  ⟨3616051, #[0xb3816a0c4281a2a02ce238802, 0x14a8284a6e8ac42028e338802, 0x801b3]⟩,
  ⟨3617847, #[0x86029129bae33890200956, 0x14ada84689ce238a6e00956, 0x80347, 0x5385625a6ab88e211ce255802, 0x1813e3]⟩,
  ⟨3617851, #[0xcf109029bae3388a255802, 0x14a40a2738b6a9b8a255802, 0x80347, 0xdaa26408569ace2528a255802, 0x1813e3]⟩,
  ⟨3617902, #[0xa18d212b03108ae4882338956, 0xa189612b02488562b82338956, 0x803e3]⟩,
  ⟨3617910, #[0x1f250c422bae3388e208956, 0x5225856b88ae38ce255822, 0x803e3, 0x8994300896c08ae3882338956, 0x18114f]⟩,
  ⟨3618871, #[0x10eaac429b81a8aac34084638802]⟩,
  ⟨3618875, #[0x10eaa9129baca06ac240d0228802]⟩,
  ⟨3618971, #[0xd1acaaa81a4a9060bd021d8a2, 0x34c42c0aa24181a4a8a200d02, 0x802e7]⟩,
  ⟨3618995, #[0x14e43aa29bc42c081b4084638802]⟩,
  ⟨3619001, #[0xb98d22992b1080e1dd020e81a, 0xb9aaa4192a28d03108760b81a, 0x803e3]⟩,
  ⟨3717483, #[0x6cb0613b2a1280a0aca21ed02, 0x8284e6382a1e84b28b2a02d02, 0x802a7]⟩,
  ⟨3726427, #[0x6293699aea15853288a340802, 0x62a624d852ba857408a328802, 0x801eb]⟩,
  ⟨3729755, #[0x20664b42318166c9122880283d02]⟩,
  ⟨3730523, #[0x26643a824493633817288a340802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part07Safe : Family 0 11 even13Part07 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part08 : List Profile := [
  ⟨3730715, #[0x286989ea4d8163391328d02008a2]⟩,
  ⟨3730763, #[0x262a19b205a8a318b72884a00d02]⟩,
  ⟨3741415, #[0x4a919ca239f2159362cd0200ca2]⟩,
  ⟨3769271, #[0x10a048f64584670b2a00ca255bc2]⟩,
  ⟨3773111, #[0x101886e888e228b20089a7cca2, 0x4062390ae89f25588b28802, 0xf653b2a2c88a559f200ca2, 0x100887, 0x180247]⟩,
  ⟨3775031, #[0x43bc2caaa2268463891728802, 0x79b06b08e2e98460089a45ca2, 0x80093]⟩,
  ⟨3777461, #[0x146839024480e02a4e1ed020ebc2]⟩,
  ⟨3778875, #[0x146438caf084eca8a28aca340802]⟩,
  ⟨3780845, #[0x2a6608aeb9bc21bb2b2892340826]⟩,
  ⟨3781301, #[0x302b99127988af0d0229ca20986a]⟩,
  ⟨3782711, #[0x22a43892caa6ea8d0211ca238802]⟩,
  ⟨3782715, #[0x22a43b2a6ca6ea890340ca228802]⟩,
  ⟨3788059, #[0x362329367ac0669a0ee28d6008a2]⟩,
  ⟨3790903, #[0x2c68a90e05856a88334084238ca2]⟩,
  ⟨3790907, #[0x3c28a90e99aa215d0240ca2008a2]⟩,
  ⟨3791399, #[0x266539e6e99aa0581340ca209842]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part08Safe : Family 0 11 even13Part08 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part09 : List Profile := [
  ⟨3812589, #[0x62a624da86058272894a18d02, 0x28663ca24dd020e862, 0x2284d98e0683740862, 0x1008cf, 0xa1a62059372883b40862, 0x201943, 0x4d80f28a860583b40862, 0x6393603ca25cd020e862, 0x3831c7, 0x402887, 0x480183]⟩,
  ⟨3812667, #[0x1494a33a829b8a328d0200912, 0x6ca82438c22dca29bd0200912, 0x80103]⟩,
  ⟨3812715, #[0xa1c468298f3084a02802, 0x130a128284a2d802, 0x128d028280a0084a, 0x10094b, 0x4a282d020298e0084a, 0x201a07, 0x28004f, 0x33a8728d028284a02802, 0xaa01b4084a02802, 0x8484a02a0a00cc2, 0x4843e7, 0x5018cf, 0x58384f, 0x603147, 0x206a1a0a05c473084a02802, 0x63c4614a0b3080a12802, 0x287923, 0x80704f, 0x886943]⟩,
  ⟨3812813, #[0x18a03be60d8163186330a12, 0x18a258824d87a05a120dcc2, 0x80263, 0x828b6068c74087a0d8f2, 0x18cc2848c603836, 0x32803d0206806, 0x18203a121ecc2, 0x302897, 0x3821c7, 0xea31a0a1883684cc2, 0x4843e7, 0x50198b, 0xcef980e058c73083618a12, 0x605967, 0x6811a7]⟩,
  ⟨3815787, #[0xc084e9a8168284a02ca200d02, 0xc0aa2f981612b0a1580202d02, 0x80147]⟩,
  ⟨3827003, #[0x32240946a1a0b288a216b8a44802]⟩,
  ⟨3827051, #[0xc89361495202b8b3080212aae, 0xa193650a8f2884a02b8a00aae, 0x80147]⟩,
  ⟨3830123, #[0x146b8b0a34b864884a008b740aae]⟩,
  ⟨3830839, #[0x539aeb8ca29b90209d02ab842, 0xd0a26c9a6e068e21180340aae, 0x80097]⟩,
  ⟨3830843, #[0x26a35ae234b863390340aae28802]⟩,
  ⟨3830875, #[0x28635b263398e168c311846ab802]⟩,
  ⟨3830891, #[0x6b26baa8e4884a02c4600aae, 0x4a2bab0212d02008ae48aae, 0x1aba9231184a2ba8e00aae, 0x10094b, 0x18026b]⟩,
  ⟨3830899, #[0x26a89b266b9f328847408e2ab802]⟩,
  ⟨3867575, #[0xf24284622b6a70ba73095600be2]⟩,
  ⟨3868391, #[0x186a39424d8f68883711a4f00842]⟩,
  ⟨3868471, #[0x238f6f980b3084e55c0280802, 0x3da121184ef99e290cc200c02, 0x801af]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part09Safe : Family 0 11 even13Part09 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part10 : List Profile := [
  ⟨3868475, #[0x5bb6ae98a25590b309e2f8802, 0x33a12f984e28cc290c0278802, 0x80103]⟩,
  ⟨3868519, #[0x212f9cc24884b0083690842, 0x14212c464dcc290c020d842, 0x801af, 0x4988614be6809573084300836, 0x18114b]⟩,
  ⟨3868526, #[0x8e3d9863393711a0210cc20dc02]⟩,
  ⟨3869499, #[0xe9cc280be2558020284e, 0x80ba6138b600be330956, 0x802cb, 0x2cae98a330a0213be255802, 0x1810e7, 0x10eb2c02428a28080330956, 0x2cae98a213be28080330956, 0x302903, 0x38216f]⟩,
  ⟨3869591, #[0x2d90e2490728c0213d020080e, 0x3a67084730c46f88022280e, 0xb2e9be24188b28d020080e, 0x1009a3, 0x180207]⟩,
  ⟨3869595, #[0x16e0490e6ca022c80e00ca300d02]⟩,
  ⟨3869597, #[0x3a728d0280806038b2f882e, 0x3a68a8b33080684be20382e, 0x801a7, 0x418922c87a2282e03c0328d02, 0x18108f]⟩,
  ⟨3870011, #[0x1494a51c468ac02a08a330802, 0x4dc46439468a8a2a0c0330802, 0x80103]⟩,
  ⟨3870109, #[0xa3972249c60382f00a1328806, 0x5ca6230892718628482f00ca2, 0x800b7]⟩,
  ⟨3870137, #[0x28e849c62882e98ca300806, 0x1b228d029882e71c0328806, 0x800cf, 0x439b22882a71d0281c0328806, 0x1810cb]⟩,
  ⟨3870263, #[0x1ae14be63880a93c02a0d0288802]⟩,
  ⟨3870267, #[0x1023390ef9a4f00a83408a288802]⟩,
  ⟨3870365, #[0x1274906248f690c0218c469382e]⟩,
  ⟨3872311, #[0x246f9c0293d028880a38802, 0x1e6f990340a4e8884300826, 0x80053, 0x5394a3884700ca29090b40802, 0x1811af]⟩,
  ⟨3872315, #[0xe99e728be28896f4090a28802, 0x3a63493693a434090a28802, 0xf8ca301a425b90a28802, 0x5b8a330a224280300c46, 0x181137, 0x200853, 0x280013]⟩,
  ⟨3872359, #[0x26b3081212c025588e0d842, 0xf72881300a2223d0210836, 0x80187, 0x5394a2192300ca290d0210836, 0x1811af]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part10Safe : Family 0 11 even13Part10 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part11 : List Profile := [
  ⟨3872371, #[0xdaa4340a4f0084a11836, 0x9094adac0212d0211802, 0x8030b, 0x26aa3a4e38c025586e11836, 0x181127, 0x3e700a4e9086a3880b40836, 0x14af886e3884728a4301836, 0x302853, 0x3821af]⟩,
  ⟨3872374, #[0x1423d9864db6a88a4f0084340836]⟩,
  ⟨3872483, #[0xa394e5092a03c4700a4e2c802, 0x53a8e5092a3dc02938b311802, 0x80187]⟩,
  ⟨3873335, #[0x1e624c028aca2b0a6a3884600d02]⟩,
  ⟨3873339, #[0x1e66cc0240a2b28ac29a8a340802]⟩,
  ⟨3873435, #[0x3a7288d28bac24a8a340802, 0x1679a4f018a28b92b11802, 0x80247, 0xb2be2798564192a938a200d02, 0x18110b]⟩,
  ⟨3873847, #[0x10e24c028a84728a6238d02b0802]⟩,
  ⟨3873851, #[0x4da2a1581728d0298ac228802, 0x4da2a0585711cc2988a2b0802, 0x8010f]⟩,
  ⟨3873977, #[0x419b298b0ab0c47008060e8a2, 0x50228a6233ac20bca300806, 0x16b08a26ca621bc060bca2, 0x100a2b, 0x18010f]⟩,
  ⟨3877179, #[0xd1be63ca6e55a2a02cc213802, 0x2ca559b20291213cc281802, 0x10eb28a213a0a4480281cc2, 0x1008e7, 0x180017]⟩,
  ⟨3877277, #[0x5be68191203ae74081a0e806, 0x299c2b9c023ca0a0e81a01d02, 0x80097]⟩,
  ⟨3877305, #[0x20a8ac46b9a6e3ccc20b806, 0x3e644a12038b33082e9b806, 0x800a7, 0x5a0a28c4644a06b9cc20e806, 0x1811a3]⟩,
  ⟨3881015, #[0x3462594e06a6ec0aa2118e340802]⟩,
  ⟨3881019, #[0x10e44be69b81ac0902a8d0228802]⟩,
  ⟨3881145, #[0x2e644a6ef98a6c080e0682f40806]⟩,
  ⟨3884347, #[0x136dad02148f2ab94602aea008d6]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part11Safe : Family 0 11 even13Part11 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part12 : List Profile := [
  ⟨3884395, #[0xdab26e9947308caba84a02802, 0xdaa12f8cc213946ab80a12802, 0x80123]⟩,
  ⟨3884843, #[0x38ae1c06138ca2d8e635802, 0x3a63284ef88e7408b6008d6, 0x80153, 0xda947408ca13be23d8d602802, 0x18114b]⟩,
  ⟨3884899, #[0x14a5184ee195614c02128b730802]⟩,
  ⟨3884906, #[0x14a329464dc4612c03308362d87a]⟩,
  ⟨3887719, #[0x1f215b869aa4612a4e0dd0248842]⟩,
  ⟨3891515, #[0x40254b26d09561184e398d616802]⟩,
  ⟨3891547, #[0x402c9b421384b118ca2b85a06802]⟩,
  ⟨3891563, #[0x146f8b6a84ae6ab9233080a0084a]⟩,
  ⟨3891571, #[0x15300b26b99562d81a4084a16802]⟩,
  ⟨3895351, #[0x40254b4253ae202cc22195600902]⟩,
  ⟨3895355, #[0x4029a94edaae20685a5590228802]⟩,
  ⟨3895387, #[0x9a84a06b86c0aae31d0211802, 0x22e348c29a81ac0d0211802, 0xc68b84606b0200d02, 0xc68bae2da84600d02, 0x1814a3, 0xb8a6a8b8c6da84600d02, 0x28230b, 0x300aeb, 0x380403]⟩,
  ⟨3895399, #[0x18e25ae61594ec0cc20995610922]⟩,
  ⟨3895403, #[0x18eb9b8615cc2c080a5584a48802]⟩,
  ⟨3895405, #[0x18ee1ae60680ac0aae1bd0209922]⟩,
  ⟨3895406, #[0x18e25ae65385609b033084255922]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part12Safe : Family 0 11 even13Part12 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part13 : List Profile := [
  ⟨3895411, #[0x40254ae653b020685a5584638802]⟩,
  ⟨3895414, #[0x18eb98562594e09b033095640842]⟩,
  ⟨4569271, #[0x2e653b02558461589638916f1802]⟩,
  ⟨4670391, #[0x2c946f89071085a0480255baa, 0x2c88641812f885b1080255baa, 0x800f3]⟩,
  ⟨4678071, #[0x326028e25490700b427495606802]⟩,
  ⟨4678551, #[0x442f884616baa22802, 0xb2e1c021690604802, 0x802e7, 0x74c021189622baa03802, 0x18120b, 0x25c0280b4a11baa04802, 0x3ab0080e1185a0088a, 0x118962280eea802, 0x1181ad0a020080e, 0x4039a3, 0x483113, 0x502a0b, 0x58210b, 0x1d30084684baa2588a03802, 0x6b4284c02168020388a, 0x50708f, 0x78690b, 0x806327]⟩,
  ⟨4679863, #[0xb1c0254a2a388465581a74802, 0x25a66118e300a2a009567481a, 0x8010f]⟩,
  ⟨4679917, #[0x2ca02c021d82648956359d2, 0xaec88960182674816558d6, 0x80347, 0x2b8c68caca0981a0587674956, 0x181093]⟩,
  ⟨4906075, #[0xa9ac2148d645b8615b8a28802, 0x7aa82458c235856e2b8600846, 0x8010f]⟩,
  ⟨4936551, #[0xc984a928b65495600922c2c06, 0x78a4a219222db8655c0600b0a, 0x80147]⟩,
  ⟨4954679, #[0xe89e7009021089abba4e45826, 0x9190e40c0210aee0989a93916, 0x80093]⟩,
  ⟨4954683, #[0xc194e40856bba4e2891655802, 0x3490253856bb8a20095693916, 0x8010f]⟩,
  ⟨5096167, #[0x92a4e54886d88bb018024889a, 0x92952218ba48b6293c060089a, 0x80187]⟩,
  ⟨5123309, #[0x1823a9222baab08acea383720876]⟩,
  ⟨5138669, #[0x18e60ac72080e6292319862b3836]⟩,
  ⟨5148270, #[0x4c886f188e90aef198222eace, 0xd99225289210acf20c6688836, 0x80187]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part13Safe : Family 0 11 even13Part13 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part14 : List Profile := [
  ⟨5148278, #[0x6190ad9c82a282238916b38ba, 0x61852f1a8abb8e245822268ba, 0x80143]⟩,
  ⟨5151854, #[0x7bb06b0a6210c8226c6648826, 0x34ac2488422482720a6226c66, 0x800cf]⟩,
  ⟨5151862, #[0x2a614c22b08920b89b20916108e2]⟩,
  ⟨5161703, #[0xbbb2664886d8832488431989a, 0x92952608120988eea8431989a, 0x80187]⟩,
  ⟨5163623, #[0xe1b626aa66099922692210c66, 0x3860d99221a660484226c66, 0x15221836238121099226c66, 0x100817, 0x1801ef]⟩,
  ⟨5163630, #[0x92943208264ca666184226c66, 0x35932bb98650826b3a6610c66, 0x80383]⟩,
  ⟨5167159, #[0x26a05892b082f20c66a989a108e2]⟩,
  ⟨5167163, #[0xe1ac2b38d645902a9856008a2, 0xe185ab0ace35902008a2a9856, 0x800d3]⟩,
  ⟨5167214, #[0x2ea7b89320aa626a660892220c66]⟩,
  ⟨5167222, #[0x362e19760cac2159922685a38842]⟩,
  ⟨5355703, #[0x22ab9bc211b2a258e2459560081a]⟩,
  ⟨5362359, #[0x11b8238aeec18021589a16a4e, 0xf615aee55902f085a00a4e, 0xf6408565480255bc216a4e, 0x1008b3, 0x180247]⟩,
  ⟨5363895, #[0x99b6209aeef085a1595640842, 0x21b82bbb2a1690255802, 0xe2caaee2690e00816, 0x3895600b2a0585a, 0x2e0e20595600b2a, 0x20180b, 0x2810b3, 0x30094f, 0x46728e216802bbbc255856, 0x403a67, 0x48022b]⟩,
  ⟨5364279, #[0x382c19e6bb84615a4e388024589a]⟩,
  ⟨5364283, #[0x2c6c190ebb902158a23591600956]⟩,
  ⟨5364375, #[0x362f0aee1185603a4e1688a0089a]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part14Safe : Family 0 11 even13Part14 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part15 : List Profile := [
  ⟨5464539, #[0x10613b26738a2d081a1698e00c46]⟩,
  ⟨5464987, #[0x326b9906738122881a9b85a00c46]⟩,
  ⟨5465451, #[0xc984eea8cb0084a02c46a3802, 0x1484e828d639a8f0080b11802, 0x80147]⟩,
  ⟨5478967, #[0x3a28a90a79847008e311a4e00916]⟩,
  ⟨5478971, #[0x3a234aa28a902158a293c4600916]⟩,
  ⟨5481373, #[0x3a270c023281b118624583a, 0x3a27080e18c02069171183a, 0x800f3, 0x2392e7080e18c46069170083a, 0x1812e7]⟩,
  ⟨5552311, #[0xa9a6e09b2a06902bbb4a10ace, 0x2a60b85638842bbbc6b3916, 0x3a03902f184215aee45ace, 0x100907, 0x18014f]⟩,
  ⟨5560503, #[0x2c61083a3885626bc6bb85a, 0x1060e84238856b385abbbc6, 0x80383, 0xcaa6e08e21689a15842bbbc6, 0x181267]⟩,
  ⟨5564599, #[0x266e083a0585a389ce0684226aee]⟩,
  ⟨5564647, #[0x26624b427382616bc61089a48aee]⟩,
  ⟨5647591, #[0x9259a8252826ea88b08a8f11842]⟩,
  ⟨5647597, #[0x1823aaaa2b9220dc22eaa8f11876]⟩,
  ⟨5647815, #[0x7096a3c88b11c22ea83ad2842, 0x1ee5a81b11a8e138f308842, 0x16225baa03b4a8483b08842, 0x1009c7, 0x1801a7]⟩,
  ⟨5672647, #[0x186598f624a8aa3836f188b11842]⟩,
  ⟨5678791, #[0x649eb0888a588f6d28420dc46, 0x28af196203836d281311842, 0x28a58837118f6f1926d2842, 0x100987, 0x180223]⟩,
  ⟨5678798, #[0x36622992a2b4a0d88311962, 0xa288aea8820db4b11962, 0x52a2882f19820db4a, 0xf622a8a58bc60db4a, 0x181133, 0x200897, 0x280187, 0x366a283619b4a6496311882, 0x7231962a283626882f1b4a, 0x403897, 0x483223]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part15Safe : Family 0 11 even13Part15 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part16 : List Profile := [
  ⟨5685943, #[0x3662ebaa73902428022685a, 0x76408ba4280e0ebc62685a, 0x800f7, 0xd888e228ba0090a73bc61689a, 0x181153]⟩,
  ⟨5685991, #[0xee1b626ab2a0c922f18421689a]⟩,
  ⟨5693623, #[0x3269b9ced0aee099021681a1089a]⟩,
  ⟨5693659, #[0x2aaca84a06b4263806168460dc46]⟩,
  ⟨5693671, #[0x152aab2ad9886ea8361085a26922]⟩,
  ⟨5693677, #[0xca896ea886d9862d292226836, 0x3b2260bab0886248836d289a, 0x80153]⟩,
  ⟨5694103, #[0x32708b42bb81a1188a0389a16802]⟩,
  ⟨5694107, #[0x326d09ce9b8d6428c2118031185a]⟩,
  ⟨5694109, #[0xc292baa1a9ce29c460e916, 0x26e3d9ce4289ad2806, 0x3aa4289a299ce45806, 0x100883, 0x18a6ea9ce2690a4583a, 0x201b67, 0x280387, 0x32a428062680e29baa25916, 0xc21d8a67390aeac460e916, 0x403b67, 0x483327]⟩,
  ⟨5694151, #[0x2aacaaeef18123d85a588ae0089a]⟩,
  ⟨5694158, #[0x3263bc224caeeea8ae1682226962]⟩,
  ⟨5694163, #[0x32644bc6119163dc4649802, 0x10aca846ea9261280245c46, 0x80367, 0x24acabaa129260091611c46, 0x10aca9923d8020484645c46, 0x201983, 0x2812ab]⟩,
  ⟨5694166, #[0x326d9c423b90a49846ea9160889a]⟩,
  ⟨5694170, #[0x2aad9b2a3d98235866119160dc46]⟩,
  ⟨5694172, #[0x2aac8c222586658882ea91626836]⟩,
  ⟨5823579, #[0x2c2628c6989b214c6728b8a28802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part16Safe : Family 0 11 even13Part16 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part17 : List Profile := [
  ⟨5827675, #[0x266a098a148c66cca3198a2e2802]⟩,
  ⟨5838567, #[0x719ca52886049562ec0600ca2, 0xf61588e22956748bb28802, 0xba3d94a74ca222802, 0xf8489d328802, 0xf02288e00c06, 0x201a4f, 0x1288bb0188a23826, 0x30280b, 0x381053, 0x7288623812748ba00ca2, 0x484183, 0x500987, 0x580167]⟩,
  ⟨5840109, #[0x3189272ac2058620e95701ca2, 0x2194e228165283a18ba655cc2, 0x801c7]⟩,
  ⟨5853927, #[0x186219ca2c8130194e2380328b8a]⟩,
  ⟨5855415, #[0xa8a6701a2a438923884328b8a, 0xa885a11a2ae980238ac6e2ca2, 0x80033]⟩,
  ⟨5855469, #[0xba95231ac650ba7309560e862, 0x548d221922b1956e98620ecc2, 0x800eb]⟩,
  ⟨5870263, #[0x4067290af089a40ca279802, 0x3a240b061580a4595600ca2, 0x800b3, 0x118f67488af0b2a7989b28802, 0x181087]⟩,
  ⟨5872183, #[0xe880aa8b2a05ca2268e200916, 0x91ac2028e2e981600ca226916, 0x80093]⟩,
  ⟨5872187, #[0x3a234ac28a856408a32895600916]⟩,
  ⟨5882599, #[0x2eecab63308ba229420089a, 0x860ebc2ca95248cc21089a, 0x8000f, 0xb23dc0649bc32888e0089a, 0xf62283a50c06f0ca21089a, 0x2019ab, 0x281187]⟩,
  ⟨5886135, #[0x1caa99d253b2ae28864080a00ca2]⟩,
  ⟨5886171, #[0xed89d28b9824ab2a11ca2e2802]⟩,
  ⟨5886183, #[0x3c221b620289aca80328922, 0x861694e0e842e2ca2ca922, 0x801cb, 0x3253aee21b6210b8a48cc2, 0x6a15202b8b30b8200922, 0xbb9820984330b8ae0922, 0x28204b, 0x301aa7, 0x3811cf]⟩,
  ⟨5886189, #[0xf08c6d8aee1889a0994330b2a, 0xc6bbb8ae0cc218b2a0c942, 0xc654862e0b8a50cc209b2a, 0x10080f, 0x1802a7]⟩,
  ⟨5886631, #[0x36273a4a2e8861688a268032888e]⟩,
  ⟨5888055, #[0x3828aa66bb8160b85655cc2108e2]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part17Safe : Family 0 11 even13Part17 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part18 : List Profile := [
  ⟨5888059, #[0x3c28a90e99aee1590330956008a2]⟩,
  ⟨5888109, #[0x14e34ac2d895728886488620cc06]⟩,
  ⟨5888551, #[0x2c6a8ba654812218162680b30802]⟩,
  ⟨5888555, #[0x2c253812059521580b309563d802]⟩,
  ⟨5888557, #[0x2c253b6205ca22180a5583301806]⟩,
  ⟨5888558, #[0x14e6a8f65dc065584328832, 0x2cae09ab309560c842, 0x382bb85a0c842, 0xe8bb8222ec06, 0x1810f7, 0x1308ba08ba654956, 0x282247, 0x300887, 0x6a8d62eba60885a55952, 0x403a2b, 0x480307, 0xb0a2a21ca25dba65585a0c842, 0x5852c7]⟩,
  ⟨5909741, #[0x18a4889203baa528366386319c46]⟩,
  ⟨5909819, #[0x52baa13a0a28a8e9bc4644802, 0x52baa289b213a8e9bc4644802, 0x800cb]⟩,
  ⟨5909867, #[0x3384e8284a63baa02c4719802, 0x122ea84a8480b1998ef9802, 0x1226380a82bab11c6612802, 0x100a83, 0x180143]⟩,
  ⟨5909965, #[0x2626298205882f9baa0da1319806]⟩,
  ⟨5912939, #[0xc084e05a0a1280ac280311c66, 0x6c98aa88163cb0a0280319c46, 0x80147]⟩,
  ⟨5913415, #[0x2068baa22d81a498f71181719802]⟩,
  ⟨5924155, #[0x3221481a54a263080a82b8b19802]⟩,
  ⟨5924203, #[0x4a248b431980a0084ae2a0a, 0x14a48baa128aee2a0a00c66, 0x80323, 0xd0a2648ca23980b19a0ae2802, 0x181147]⟩,
  ⟨5927275, #[0xc9aea31b0a12c462d80232c66, 0x5384e34b0a398cb19c462d802, 0x80147]⟩,
  ⟨5927991, #[0xd0a265281ae1c66118e200b8a, 0x1ae54912b8cc2008e2e2846, 0x112c9832118e2e2cc2, 0x4b4c253846e2826, 0x7c04600c6638b8a, 0x20186f, 0x28114b, 0x8985610b260c90330b8a, 0x3831af, 0x400897, 0x48026b]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part18Safe : Family 0 11 even13Part18 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part19 : List Profile := [
  ⟨5927995, #[0x152a1cc240b8ac98a215802, 0x6c46c9c66ba8c211802, 0x56e1a8e408a2ba802, 0x1f0a39022885711802, 0x1810d3, 0x20094b, 0x280343, 0x26a3494e3390228c6711802, 0x26aba90253a8e158a200c46, 0x403ae3, 0x4830d7]⟩,
  ⟨5928027, #[0x30a6385a30c4611b2615802, 0x33ca2c9c66e283611806, 0xc216846b885711802, 0x5631c460d846, 0x1682885711802, 0x2018c3, 0x31846c08560dc46, 0x302b27, 0x38128f, 0x4008d3, 0x480343, 0x28f2885231856e28a2c9802, 0x26a338c234b2611c6711802, 0x6058d7, 0x685227]⟩,
  ⟨5928043, #[0x34206aeac980b1992311802, 0x1289420db262bc66e2806, 0x142e1b8aa38ae0d806, 0x50a8f118ae01836, 0x61580b11836, 0x2b8060d856, 0xfa1222b836, 0x302943, 0x382153, 0x40185b, 0x4810d3, 0x50094b, 0x58026b, 0x152d081a0292319b26e2802, 0x18ed080ac992212c6711802, 0x7068d7, 0x786227]⟩,
  ⟨5928051, #[0x89b021481b19b8602b8a38802, 0x6bae319b8611b8a38802, 0x7a04615b273080238b8a, 0x100953, 0x6c66e1b02118e200b8a, 0x6b91211cc2c98e200b8a, 0x282153, 0x301a27, 0x38026b]⟩,
  ⟨5937719, #[0x238ba9aca2a8b0638c660089a, 0x1194e38b0a79802cab0645c46, 0x8010b]⟩,
  ⟨5937723, #[0x4294ec2b2a918a20591711802, 0x12a88162894f11b2a00916, 0x10a9182e0586e28b2a45c46, 0x1009b3, 0x18010f]⟩,
  ⟨5938267, #[0x192628c6b0a6a6cc660580228c46]⟩,
  ⟨5948135, #[0x186e19aaea8320484a23c6610b8a]⟩,
  ⟨5952603, #[0x362649ea8baea458c215c4611802]⟩,
  ⟨5964727, #[0xb23d9462381270be730c0255802]⟩,
  ⟨5965543, #[0x6185212a8e938ba22c0200c46, 0x5271a4e6b8bb0088a55802, 0x2674942f988a9395610c02, 0x1008f7, 0x180183]⟩,
  ⟨5965671, #[0x101ca250be213a0255802, 0x2d852f884f01a0311802, 0x8024f, 0x3a6508b730be28084e00956, 0x1810f3, 0x21986148ba8084f30c0311802, 0x28214b]⟩,
  ⟨5965678, #[0x8e21986ea8ba8084ea382311c02]⟩,
  ⟨5966651, #[0x16e398b643be32884e8095600c06]⟩,
  ⟨5966743, #[0x2d9a293be24184f01c460080e, 0x428ba4390622c03308031180e, 0x80207]⟩,
  ⟨5966747, #[0x16e2d9a213baa80be20380301c46]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part19Safe : Family 0 11 even13Part19 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part20 : List Profile := [
  ⟨5966749, #[0x8e2da0242baaf880e0b80701c46]⟩,
  ⟨5967085, #[0xa096701baa22826f8c461894a, 0x719722482622c025286330c46, 0x800cf]⟩,
  ⟨5967309, #[0x18a5ca626083620be700cc284806]⟩,
  ⟨5969511, #[0x8700a4e88a8e1092711836, 0x222f988700cc21095649836, 0x80247, 0x9194a21a224884330c0311836, 0x181053]⟩,
  ⟨5970487, #[0x9279a2a11c02b0a6a3880311cc2]⟩,
  ⟨5970491, #[0x1e66cc0240a2ab0a6a28c4730802]⟩,
  ⟨5971053, #[0x14eb288700a6a529233086255836]⟩,
  ⟨5980635, #[0x3aa60b86849ce008b6, 0x60baac9b8a008b6, 0x8a3e216c46008b6, 0x100ca3, 0x180403, 0x130ba603982e1b8a2d802, 0x2820f3, 0x1d23580ec9982e98b711802, 0x3832eb, 0xca30c06f8a12ea9822d802, 0xc2748b673b2660802eac46, 0x504aeb, 0x584107]⟩,
  ⟨5980903, #[0x9298701832eac460488e1084a, 0x92b26e9953309421295604842, 0x80183]⟩,
  ⟨5981547, #[0x52b873094613ba6558b612802, 0x52be33084ee9952558022d84a, 0x80143]⟩,
  ⟨5981643, #[0x74c020ab2660baa2dc4603806, 0xe9b2603b8b30802, 0x2c3e311c0612802, 0x100ca3, 0x406c9b8aea98203802, 0x2019c3, 0xc9c03118c603baa2d802, 0x302a8f, 0x4060abe2ea9828480e2d806, 0x403967, 0x4801c7]⟩,
  ⟨5981863, #[0x74be2939ce028871196604802, 0x74b2728ba60288659812e2802, 0x80243]⟩,
  ⟨5981923, #[0x406549ae93b8a2e80e48802, 0x152739433081212b8a2e802, 0x801c7, 0x1694293ba6548ba0484ae2802, 0x181187]⟩,
  ⟨5981995, #[0x54b8a2e8d7018ca13802, 0x328bb019e31184e3d802, 0x803ab, 0x522dc0613b86788e655802, 0x181147, 0x51be2329e22d84e3dc4701802, 0x28224f]⟩,
  ⟨5982051, #[0x51b2692ca24884a2dc0655802, 0xe1a4b308b64895612802, 0x92ba648957288b612802, 0x10085b, 0x24a6b923018bb2884a55802, 0x201947, 0x28014b]⟩,
  ⟨5982058, #[0x14a50a42eabe212c460dc062d866]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part20Safe : Family 0 11 even13Part20 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part21 : List Profile := [
  ⟨5984871, #[0xe99860c84a92cc22381311842, 0xa9a94e239ab0181255802, 0x618121283610c071188e, 0x9a84a938420d92301956, 0x181387, 0x200887, 0x2803e3]⟩,
  ⟨5997239, #[0xe9a4e4188a42bc255802, 0xe990af09060491655802, 0x804a3, 0x3a328c024180a459560e86a, 0x1810b3, 0x40be60380a1aa4e4583a26c02, 0x2820f7]⟩,
  ⟨5997287, #[0x2eecacc2f080a5088a0089a, 0x61ba6f0942229d226802, 0x61be65088a10c062683a, 0x1008b3, 0x180193, 0x3e6028862388a00cc30089a, 0x2ee60cc22383a22c021089a, 0x302ba3, 0x38200f]⟩,
  ⟨5997469, #[0x8e4b8baea80e459c311c021a83a]⟩,
  ⟨5997493, #[0x83a02e880a40cc3009561a83a, 0x228f602be641cc21ac020e956, 0x800f3]⟩,
  ⟨5998029, #[0x28a03cc26082af08631188a, 0x3a60382a608633088a84bc2, 0x8020f, 0x58ba67080f3083b11bc21888a, 0x1811c7]⟩,
  ⟨5998279, #[0xe89eaa380e2cc025888a00c46, 0xea9ea5884aa388b008bb11802, 0x801c7]⟩,
  ⟨5998286, #[0x1c6e8a4e61962a388a20c0208c46]⟩,
  ⟨5999159, #[0xf990a3880a93c028a80245956, 0x3a69380a058124295645802, 0xe293a2a1090a0bc0245956, 0x1008f7, 0x1803a3]⟩,
  ⟨5999163, #[0x3e64390293c022890a8a91600956]⟩,
  ⟨5999389, #[0xe8aca20c024b89a1acc23282e, 0xe8a0e698c218c0226cc20b8ca, 0x80207]⟩,
  ⟨5999417, #[0x16ee894628a0e8ac0201cc20b956]⟩,
  ⟨5999473, #[0x93ba6048eb118ba059161c836, 0x146ea8eb01c461c8160d8b6, 0xe2eaa0301c46058b60d872, 0x100927, 0x1801b3]⟩,
  ⟨5999949, #[0xe88f283c026982a31cc226862, 0x328f2e99a6f08c61883626cc2, 0x802cb]⟩,
  ⟨6001207, #[0x3a62e88693b06bb9027989a45802]⟩,
  ⟨6001211, #[0x3a6538d3288125b8a24291655802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part21Safe : Family 0 11 even13Part21 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part22 : List Profile := [
  ⟨6002743, #[0x14e43b0615ca2b09561191638802]⟩,
  ⟨6002747, #[0x3a234a2b28856b09024595628802]⟩,
  ⟨6002797, #[0x2a26289234c46caa6a4886209cc2]⟩,
  ⟨6003223, #[0x3e70090a938f6798121191626802]⟩,
  ⟨6003227, #[0x40293a2e119e7118c200916, 0x5b80615a2a0b8a311916, 0x12a8a4e28a2e45802, 0x56018a28aa4e0b916, 0x18110b, 0x200be7, 0x280307, 0x4385693aa205a2a458a200c46, 0x3833a3]⟩,
  ⟨6003229, #[0x3a300a472890a238c2458622682e]⟩,
  ⟨6003239, #[0x3e6caaa29a89a048860580b30802]⟩,
  ⟨6003243, #[0x2a202c461581600cc2, 0xeca880b1181600cc2, 0x8032b, 0x53ac2158160295600cc2, 0x1813e7, 0x2ee538125596e1580b30802, 0x282307, 0x5605ac204cc23dc460080a, 0x2a202c463d80330816, 0x128b080a058023dc46, 0x48424f, 0x5013a7, 0x583a47, 0x6033a3]⟩,
  ⟨6003245, #[0x2cb00892a8a6a0289a23cc201826]⟩,
  ⟨6003246, #[0x1588ebb8823489a08cc2, 0x15aee798822697608cc2, 0x80247, 0xbb89a7988e2085608cc2, 0x9a056209e62688e08cc2, 0x201be7, 0x2813c3, 0x1e615882bb89a9a97730822, 0x22a79ac3118865da6a08cc2, 0x403b2b, 0x4833a3]⟩,
  ⟨6003251, #[0x3e643c028a90a938465591638802]⟩,
  ⟨6003253, #[0x3a2b2aa293c02269020286a09916]⟩,
  ⟨6003254, #[0x3a215aeec1a4e7989a118e208916]⟩,
  ⟨6003257, #[0x3a2bbc028aa4e409561a82e28916]⟩,
  ⟨6003258, #[0x3a300aca42a4e11956458c21b82e]⟩,
  ⟨6003789, #[0x2cae9a62248167acc22683601882]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part22Safe : Family 0 11 even13Part22 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part23 : List Profile := [
  ⟨6040813, #[0x7188a20aab18816b38773083a, 0x24922a088263c672083ab3876, 0x80183]⟩,
  ⟨6048219, #[0x1063180e69ac62d802bac6720ace]⟩,
  ⟨6052023, #[0x26643906a8893188e21083ae2cc2]⟩,
  ⟨6052314, #[0x1c23292a6caea28c661d83ab3c82]⟩,
  ⟨6052747, #[0x1a2818ca13a2f198f62db8a00c82]⟩,
  ⟨6056173, #[0x608eaaac63309220e862b3aea, 0x608eb2092273b4a0e862baace, 0x80267]⟩,
  ⟨6071221, #[0x46245bc64ba0a0282626876, 0x10282916f1a0e0e80a3d876, 0x80107, 0x119bc60292e0ea0a1d89a, 0xa8283af192f19876, 0x8e2592e8283a1ac66, 0x282483, 0x301907, 0x4625a80ad292ef182626876, 0x403887, 0x481147]⟩,
  ⟨6073435, #[0x648c6bba8a33816d2ace28802, 0x18a45aeea29b2118c2b3802, 0x112638ce30b4a7aaee11802, 0x10090f, 0x180263]⟩,
  ⟨6076471, #[0x30720ac2aa9161180238ace, 0x2a653ac211c8200916b38e2, 0x80113, 0x120aa6b08860090245ace, 0x68e2a9aee1180245ace, 0x20180b, 0x280893, 0x301057]⟩,
  ⟨6076475, #[0xd2ca94e06aa6bb902458a200ace]⟩,
  ⟨6076526, #[0x2321cb0624896b0923308ae09ace]⟩,
  ⟨6076534, #[0x112a98925d896b0cc22b8e208ace]⟩,
  ⟨6079207, #[0x3b62ca952009aa48cc22e89a, 0x2192692c620c88ee0cc21089a, 0x80187]⟩,
  ⟨6081127, #[0x1eed988699aee649222e89b19802]⟩,
  ⟨6081134, #[0xf1b6261922549aa268bb19822, 0x5d88699932bb986088ba26c66, 0x800f7]⟩,
  ⟨6082743, #[0x73bc60e8861d89abb902e085a, 0x264089a7387602cc2e0aea, 0x26a99021580a1db8226cc2, 0x100b07, 0x180153]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part23Safe : Family 0 11 even13Part23 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part24 : List Profile := [
  ⟨6084663, #[0x266e0aee0582e15cc2a989a108e2]⟩,
  ⟨6084667, #[0xd299aee53cc215902a9ace008a2]⟩,
  ⟨6084718, #[0xc1ac3188921ccc20cace48882, 0x1b8d224aa6bbace4883220c66, 0x800d7]⟩,
  ⟨6084726, #[0x5db2a0cc8224aa616ace38842, 0x14ebb8321599243b8a38842, 0x152f194f1982e1cace118e2, 0x100943, 0x18018b]⟩,
  ⟨6086893, #[0x19263982caaeed086209922d289a]⟩,
  ⟨6087397, #[0x639ced0aef308ba098764889a, 0x182d0aef309222e8760989a, 0x182d0922bb8ba09cc21d89a, 0x10098f, 0x180187]⟩,
  ⟨6088759, #[0x2660582f19b42bb81aaa89a38842]⟩,
  ⟨6088763, #[0x26e16b2206aaa44aee40ace28802]⟩,
  ⟨6088795, #[0xaa91245b22068c2b3846bb802, 0x366458c244ace6c84600aee, 0x18ec88c20bc6611ace1caee, 0x100ac7, 0x1803c7]⟩,
  ⟨6088807, #[0x18eb1b4264c66bb8860289a00922]⟩,
  ⟨6088811, #[0x18ec89926cc66bb92202ace12802]⟩,
  ⟨6088813, #[0x18e35b22aa80a50aeeb3c6601826]⟩,
  ⟨6088814, #[0x628926485acaacebb92220822, 0x18a2499210c660caee48ace, 0xc62082319b22bb99250ace, 0x100ac7, 0x18018f]⟩,
  ⟨6088819, #[0x18ec8aaa1681a44846bbace38802]⟩,
  ⟨6088822, #[0x18eb1b431982e50aee6489a38842]⟩,
  ⟨6404279, #[0x2c89603bc2d1b024081a00d22, 0x53b46b0896038162281b48802, 0x8022b]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part24Safe : Family 0 11 even13Part24 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part25 : List Profile := [
  ⟨6412855, #[0x22a92b8210aae5490209d22, 0x14ed8a4a118021595238d22, 0x801e7, 0xa882ed881654842158e293d22, 0x1812c7]⟩,
  ⟨6478391, #[0xb1b060c846bbb0a1baae38d22, 0xba66c1aee1186eab8e2c2d22, 0x80093]⟩,
  ⟨6478939, #[0x2a643a664daee058d61580228d22]⟩,
  ⟨6509415, #[0xc9a0292826daaae48b0a10d22, 0xc994692aae48b6a09b0a10d22, 0x801e3]⟩,
  ⟨6511159, #[0x1e69994e42c0211aca008e2c2d22]⟩,
  ⟨6511163, #[0x1e69994e92902b2856c280228d22]⟩,
  ⟨6514027, #[0x518ca138f2e18d70080a00d22, 0x518ca138f2da80a35c0200d22, 0x80343]⟩,
  ⟨6517095, #[0x26ab8a0a8c9f2da8260684248d22]⟩,
  ⟨6517099, #[0x26ab8a0b0084a0692200b6a02d22]⟩,
  ⟨6517101, #[0x14e32c020181a20b6a0dd22, 0x12220c020d8d6dad22, 0x1222083634b6a35d22, 0x100b47, 0x218ca188d700836dad22, 0x20187b, 0x280327, 0xc99463288300b6a358060dd22, 0x38326b]⟩,
  ⟨6517102, #[0x26ac9aae2183634922da8d610d22]⟩,
  ⟨6527543, #[0x928a9e700a6a40842bba4e09d22]⟩,
  ⟨6533485, #[0x1cba26380a069228cb6a09d22, 0xf24bbc218b6a8c82a06d22, 0xca0194e2b82606a0f00d22, 0x100aa7, 0x1802e7]⟩,
  ⟨6534254, #[0xd24da8a2b942bb82664d22, 0x5252856bb9362b82664d22, 0x80307, 0x3386ef0a8a259222b99209d22, 0x181227]⟩,
  ⟨6633655, #[0x10e53ac2038461580222acb48c26]⟩,
  ⟨6646551, #[0x3462e84e5aaca80c2600d22, 0x4709aae8084e00d22, 0xe20309aae11d22, 0x11aaf09a0200d22, 0x18106b, 0x20090b, 0x808470984eb2aae00d22, 0x302b43, 0x3802c7, 0x2c611a0225aaf0984f48802, 0x1e281846b2c2613802abd22, 0x504893, 0x58410f]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part25Safe : Family 0 11 even13Part25 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part26 : List Profile := [
  ⟨6661045, #[0x106d195602916dabc61d826, 0x20a2988b48bc6d18961d826, 0x8012f, 0x20a22bc602b46dad221d826, 0x20a228a6f187625826d1d22, 0x201907, 0x28110b]⟩,
  ⟨6662327, #[0x11b4ad982ebb88a5581a44876, 0x1d20b956b28864488a1dbc6, 0xb209902b2b464595606876, 0x100907, 0x1803a3]⟩,
  ⟨6670903, #[0x99b821185a00bc6bb89a38aae, 0x9211a2a3880348a4ebbaae, 0x362218ba0091626902bbaae, 0x100a67, 0x180367]⟩,
  ⟨6696167, #[0x142a198a0394a4d8af09c4200d22]⟩,
  ⟨6696173, #[0x867b922aa98a2bc260d87710d22]⟩,
  ⟨6696391, #[0x2867096a6b8ae4d8f309c4348802]⟩,
  ⟨6707767, #[0x1f224a66a884710826c286e04d22]⟩,
  ⟨6707771, #[0x1e69a816b190b108123580228d22]⟩,
  ⟨6707830, #[0x7caa20c88e62b0a38c4210d22, 0x4394e40a6609c429184309d22, 0x8010b]⟩,
  ⟨6721142, #[0x1ae43a82238e2888baf182310d22]⟩,
  ⟨6721223, #[0x71b665880eea88b108ba00d22, 0x1ee23892f1c42228420dd22, 0x526084a22c422ebc600d22, 0x10098b, 0x180187]⟩,
  ⟨6736439, #[0x92d8a6611aee16bc638802ab89a]⟩,
  ⟨6736487, #[0xb1b626ac420c84a6492210d22, 0x1866ac4212bc69981210d22, 0x920d88e12c420484264d22, 0x100817, 0x1801ef]⟩,
  ⟨6736499, #[0xe090b10812999921180212d22, 0x14310a66048022e99212d22, 0x360484710bc6b186a12d22, 0x100987, 0x18010f]⟩,
  ⟨6736502, #[0x10e249760d9329984a64c4210d22]⟩,
  ⟨6736598, #[0x186b1b6242bc6118222284b10d22]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part26Safe : Family 0 11 even13Part26 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part27 : List Profile := [
  ⟨6751159, #[0x1462381270baaf8c4348802, 0x4670946f8baa0480310d22, 0x800b3, 0x5180a0490603be200bab10d22, 0x1810f3]⟩,
  ⟨6751975, #[0x1862381221a222cbe2ea80310d22]⟩,
  ⟨6752103, #[0x6b8524d84b09a420dc4348842, 0x6b93690852128430983710d22, 0x8014b]⟩,
  ⟨6752110, #[0x1223c98633a022e87a0dc2710d22]⟩,
  ⟨6753083, #[0x206438c232a2a42c262e80310d22]⟩,
  ⟨6753175, #[0x2064290e418bb0981200c434880e]⟩,
  ⟨6753179, #[0x8a4266981310d220b8ba, 0x49a7098ba0bc4203d22, 0x800f3, 0x1a204c26808022ec4203d22, 0x181077, 0x4390a04a022e8030980f10d22, 0x28216f]⟩,
  ⟨6753181, #[0x8e808921e8b204c260382f10d22]⟩,
  ⟨6756135, #[0x6b94e9085309c42108274884e, 0x6ba4253843098531084e09d22, 0x8014b]⟩,
  ⟨6756139, #[0xca80c262e8f21380348c42, 0x20232c26398ba00c4213d22, 0x800cf, 0x79a6a1b8bb0984e39c420ad22, 0x18114b]⟩,
  ⟨6756141, #[0xf2538125186309c434882a, 0x8a4264d94618d231082a, 0x53a42018870982b10d22, 0x1008f3, 0x180247, 0x91a02348ba01886c2c420ad22, 0x28214b]⟩,
  ⟨6756142, #[0x32432a030984209d231084e, 0x32c26518ba08c434884e, 0x5186e3282709c4213d22, 0x1008f3, 0x1800cf, 0x799465385210c2609c4213d22, 0x28214b]⟩,
  ⟨6756919, #[0xf8a2a40aa29384310a6a09d22, 0x2a204a6a538469382710d22, 0x2a2109029a94e9382748c42, 0x10086b, 0x1801f3]⟩,
  ⟨6756923, #[0xd2919025390a93a6a28c4200d22]⟩,
  ⟨6757163, #[0x348ca8ab0a138bb10803488e6, 0x9187a80c26138bb1082a39d22, 0x80207]⟩,
  ⟨6757675, #[0x8a93710d2309a8239802, 0x5384e32c43098f348802, 0x80053, 0x1a82538e74882b1080a, 0x1808d3, 0x2011ef, 0x818ca538e613c271080a00d22, 0x302a6b]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part27Safe : Family 0 11 even13Part27 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part28 : List Profile := [
  ⟨6758839, #[0x2e6688f2828464488b09d2200b6a]⟩,
  ⟨6759783, #[0x51a0a3cc26da9228c80b48802, 0x6ba0a3ca264880b10c2748802, 0x80287]⟩,
  ⟨6760631, #[0x10e05aaa448b20981ab2d2222876]⟩,
  ⟨6760855, #[0xb9be24484606d222280eb2802, 0x24a06448470984e03aca00d22, 0x8010f]⟩,
  ⟨6760883, #[0x157099123884651b4ab2802, 0x3e238a0644d22068b2b2802, 0x802e7, 0x68a0a38912818b309d22b2802, 0x18110f]⟩,
  ⟨6763630, #[0x26aa3c4309882b892208956, 0x8648ae22bb4b10b0a08956, 0x800d3, 0x861b8af10a8e4883709956, 0x89a6a21922da82309d22, 0x21ae2088ae48b6b09956, 0x2820ab, 0x301b47, 0x38114f]⟩,
  ⟨6763815, #[0x538f251c4202c2613d225a802, 0x5294e5184eda96b0984348826, 0x80347]⟩,
  ⟨6764599, #[0x1f244aaa9a81ab2ac2118e200d22]⟩,
  ⟨6764603, #[0xd244a6aaaac240aca068a348802]⟩,
  ⟨6767415, #[0x1a84ef8846da9e209aaeead22, 0x518e2929e200846abbaadad22, 0x80327]⟩,
  ⟨6767419, #[0x32640946928a278aaedabaa00d22]⟩,
  ⟨6767463, #[0x6a832f8922ab84ada842ead22, 0x619aa8092209c02eab6a10d22, 0x80327]⟩,
  ⟨6767470, #[0xf2489466183635c022eb6a1ed22]⟩,
  ⟨6767475, #[0x126c99469284a11aaedabaa00d22]⟩,
  ⟨6767542, #[0x92946e18467093273baa08d22, 0x928e2688ba419ceda82348baa, 0x800f3]⟩,
  ⟨6769207, #[0x590e548e29390a10aae8ad22, 0xb1952118e20090a8abaaabd22, 0x803e3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part28Safe : Family 0 11 even13Part28 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part29 : List Profile := [
  ⟨6769211, #[0x590e939528aaae0090a28d22, 0xb190e40aca288d600aae42d22, 0x803e3]⟩,
  ⟨6775095, #[0x8289651b221191348c2613802, 0x2196a0c84e10b6b09d22, 0x21a0a1084e0cb4309d22, 0x100897, 0xf25180a5ab6a1380348c26, 0x201b27, 0x280347]⟩,
  ⟨6775143, #[0x82c02c88960684a0dd2248842, 0x2e6abb2200c260284b48922, 0x2e6abb2212c26488034880a, 0x100947, 0x180153]⟩,
  ⟨6775155, #[0x5196a3cb6a44c261380b48802, 0x51b265a84eda84b0980b48802, 0x80347]⟩,
  ⟨6775222, #[0xb9a0a229c221846dad2208c26, 0x3c9ce139c251846da82348c26, 0x80327]⟩,
  ⟨6776887, #[0x96b1aaeb98168a832068e348842]⟩,
  ⟨6776891, #[0x5481628aae00b234881a, 0x998162885a00aca06956, 0x80113, 0x2aa54b2244902288034881a, 0x1813e3, 0x2aa8a95240ae606d2228802, 0x168162895200a2a06956, 0x832c7, 0x38290f, 0x402347]⟩,
  ⟨6777014, #[0x386b99ce99a2a0b90221d2309842]⟩,
  ⟨6872155, #[0xc1a664d856148d6bb8a348802, 0xc1a621493635857488a2bb802, 0x801eb]⟩,
  ⟨6876251, #[0x2627ab424493605aee2881b48802]⟩,
  ⟨6876445, #[0x382c8a62ba912258060682b48882]⟩,
  ⟨6887143, #[0x16690936219f22cba6daa4f48802]⟩,
  ⟨6902631, #[0x1e251aae48a4ada8ba1e82748a4e]⟩,
  ⟨6904718, #[0x2c2798925d88ae98d620acb48822]⟩,
  ⟨6918839, #[0xba919062188a7cba6bbd2200a4e]⟩,
  ⟨6920759, #[0x92919f24084226ba6bb82693916]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part29Safe : Family 0 11 even13Part29 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part30 : List Profile := [
  ⟨6934893, #[0x518c60ab828388235c06, 0x31946f082a18a0ee9d22, 0x8006f, 0x5192209ba68380a35d22, 0x3685087a838c609d22, 0x6e09468380a0ad22, 0x282083, 0x30186f, 0x381307, 0x1c922e2946e08d60282683c06, 0x4842a7]⟩,
  ⟨6936631, #[0x54b6209d22b085640842, 0x15221ac24089a10ba6, 0x55ba6058e254842, 0x6a52238ba605802, 0x181033, 0x200aa3, 0x2802a7, 0x2a699892e9aef4880238846, 0x3833c3, 0x2eabb62b1886bbd2210902, 0x3216ac621ba655842bb902, 0x504a2b, 0x5841f3]⟩,
  ⟨6936635, #[0xa9b82b095240857488d6008a2, 0xa9aeee085630d2211802, 0xa890348aca28ac600856, 0x10090f, 0x266e0902158a200956bb8d6, 0x201a2b, 0x2800d3]⟩,
  ⟨6937127, #[0x14e799aa05ba60495293d2210826]⟩,
  ⟨6958317, #[0xba26225baa0582618d22, 0x26ca0baa0582748862, 0x282ea8264d81748862, 0x10088b, 0x1800c7, 0x164da628c8622582748baa, 0x2821c7, 0xce05a3298936ea83748862, 0x598a989360986348baa, 0x4019c7, 0x483887, 0x503183]⟩,
  ⟨6958395, #[0xa0a060693644d222d802, 0x3c93698d22ea9122d802, 0x800e7, 0x338a2ea93600a6348912, 0x10926289d2228802, 0x4d8a34880298912, 0x28204f, 0x1369881a4480a00d22, 0x3830cf, 0x401a87, 0x48114b, 0x14a28d2206a2682802, 0x1e8068a28291348802, 0x605a07, 0x36828a074881600a26, 0x2122881a05c6600a26, 0x7870cf, 0x8068cb, 0x2624da124481a2d802, 0x2624d81a4480b48802, 0x98914b, 0x40a0f3, 0xa88903, 0xb05053]⟩,
  ⟨6958443, #[0x13baa8480a828e600c66, 0xa84baa39c6600a0a, 0xf28c81a02d2200a0a, 0x10098b, 0x180227, 0x4e3384aeaa0a6380a00d22, 0x282207, 0x8181748a0a1280aea802, 0x4b19a128281602802, 0x3688184a02d2205802, 0x484263, 0x503a87, 0x1488f22dbaa00a0a, 0x2d220084aeaa0a, 0x68614b, 0xa8298f4884aea802, 0x787207, 0x803923, 0x88584f, 0x903143]⟩,
  ⟨6958541, #[0x26233a32059363cbaa1883625d22]⟩,
  ⟨6961515, #[0x8c84ec0816398028280ac2d22, 0x232018e6c28d22d83682d22, 0x638c6828b60d84ac2d22, 0x8280234b0b488b6, 0x5c0028280ac2d22, 0x20198f, 0x4e63b0a008b682d22, 0x302923, 0x38106f, 0x400943, 0x480207]⟩,
  ⟨6968167, #[0x1e2518f2929222d802abb8748b0a]⟩,
  ⟨6969959, #[0xb1a4a62aae549221082748b0a, 0xb180a1281654812ab80348b0a, 0x801ab]⟩,
  ⟨6970423, #[0x14a0caeae19ae11aae38b0a1bd22]⟩,
  ⟨6970427, #[0x14a9a902baaaee18d633d22008a2]⟩,
  ⟨6970459, #[0xb098a98816e1856c28a348802, 0x34ac230a6215b8635d2200846, 0x8010f]⟩,
  ⟨6970475, #[0x48ac23384a02aaee1d22c2802, 0x48aea33aae1280b48b0a00b86, 0x80267]⟩,
  ⟨6970483, #[0x1f299a826284615b86c28e348802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part30Safe : Family 0 11 even13Part30 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part31 : List Profile := [
  ⟨6972727, #[0x326a18b6168e25a9520691200b8a]⟩,
  ⟨6972731, #[0x3221484e39a0a02c663595200b8a]⟩,
  ⟨6972779, #[0xc9922a3baa02aae5484a00b8a, 0xa1922a38d639aae02b8600b8a, 0x80147]⟩,
  ⟨6974519, #[0x14a14a820ca8ee181a38912e2842]⟩,
  ⟨6974523, #[0x10ec8a6240a2719b8606b8a28802]⟩,
  ⟨6974555, #[0x342898c699816ab8a206d22e1802]⟩,
  ⟨6974571, #[0x266d0aea48aae1281a02b8748802]⟩,
  ⟨6974579, #[0x89a8e52846ab81ae28e2e1802, 0xa18166280aab81b488e200b86, 0x80267]⟩,
  ⟨6975847, #[0x146c9aea12aae258b600b0a48d22]⟩,
  ⟨6975851, #[0xb88d20184ae1aaec28b60ad22, 0x8c84e348ca39b0a00b87488b6, 0x80147]⟩,
  ⟨6975853, #[0x14235aeaabb86d080609d22, 0x142bab423582625806abd22, 0x80327, 0xd235806ab886d0b860dd22, 0xba81a01b42ab82748896, 0x3c82a068b601aeaabd22, 0x28200b, 0x301b27, 0x3810af]⟩,
  ⟨6975854, #[0xcb02baa321989620b0a32d22, 0x3c94e08aeaab942258b6c2d22, 0x80147]⟩,
  ⟨6976567, #[0x53ae2a381a40aae5482610b8a, 0x9aa26a381a118e2e1aae00b8a, 0x8014b]⟩,
  ⟨6976571, #[0x34253ae21690206aae54b8a28802]⟩,
  ⟨6976603, #[0x2269ab02348c206aaee1d2211802]⟩,
  ⟨6976619, #[0x26abab021281a4880ae1aaf48802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part31Safe : Family 0 11 even13Part31 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part32 : List Profile := [
  ⟨6976627, #[0x26a89b027c846e181aab8e348802]⟩,
  ⟨7013303, #[0x1190a229c301a4ef8b6a55802, 0x2c8f222c0670baaf8956da802, 0x80087]⟩,
  ⟨7014119, #[0x862c88e90d22f8baada802, 0x862380a88baaf8b6b48802, 0x801c7, 0x149d2228862ec02da95693802, 0x181127]⟩,
  ⟨7014247, #[0x8e6188613a022eb6aeac0348802]⟩,
  ⟨7014254, #[0x8e618864d84280baa0db6b00d22]⟩,
  ⟨7015227, #[0xa213baab2a0301be255802, 0xa27884e93acaf880255c06, 0x8010f, 0xa232be28090aea802b2d22, 0xa213baab2a0200c06f8956, 0x201903, 0x28116f]⟩,
  ⟨7015319, #[0x206689062e84f00baab28034880e]⟩,
  ⟨7015323, #[0x10e2ca4eb2a02f880f48802, 0x709a693c02b28022ed22, 0x68baa00aca80be203d22, 0x1008f3, 0x18010b, 0x119a213a0200be203baab2d22, 0x28216f]⟩,
  ⟨7015325, #[0x8e808ba4280603c02ea82eb2d22]⟩,
  ⟨7017319, #[0x868092210b6a93c020dd22, 0x4a5184248b6ac2836f8d22, 0x803a7, 0xe99864894693842f8b6a0dd22, 0x1811e3]⟩,
  ⟨7018087, #[0x24212c02da92348a4e10836, 0x26a48c021284293b6a0dd22, 0x80187, 0x14e21c0248a4210a4e0dd22, 0x14f0088648a4210b0a0dd22, 0x20194b, 0x2811af]⟩,
  ⟨7018279, #[0x1e65194e23b6b00b0a10d2213826]⟩,
  ⟨7018283, #[0x14a32a02dac02c28ba3984f48802]⟩,
  ⟨7018285, #[0x17253a4e518d2da80748826, 0xf2788bac2c02518060ad22, 0x800b7, 0xa40293956, 0x101a4e558ba, 0x201be3, 0x4024db0a09956, 0x3028f3, 0x5380609a4f01956, 0x40387b, 0x3e221a4e1b82a55c06, 0x504973, 0x20be255946938060ac06, 0x605a6b, 0x1e22e8ca51b0a01c0209d22, 0x70694b, 0x781247]⟩,
  ⟨7018286, #[0xba32c02daa4e0986f4884e, 0x8232a02dad2208a4f0084e, 0x8026b, 0x2e9463286f00b0ada8274884e, 0x18114b]⟩,
  ⟨7019063, #[0x1008baa89029aaca1ba4e09d22, 0x56a881610a4eb2a6a09d22, 0xb0090a1b8269aa4eb2d22, 0x1009e7, 0x180093]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part32Safe : Family 0 11 even13Part32 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part33 : List Profile := [
  ⟨7019067, #[0x1e7009025390a9a8a2b2a4e00d22]⟩,
  ⟨7019307, #[0x206788cb0084eb2b0a2e8e600d22]⟩,
  ⟨7019819, #[0x20632c025384eb28e6c280b48802]⟩,
  ⟨7029607, #[0x51a4aab8b64884a00b8748baa, 0x619aa8092209c0348842eab6a, 0x80327]⟩,
  ⟨7029614, #[0x3263284a5183631c0210bab48b6a]⟩,
  ⟨7030123, #[0x14b2701aea559523980a008d6, 0xcef884e54baa0080a5584a, 0x28f00956138e602802548d6, 0x100b27, 0x180123]⟩,
  ⟨7030567, #[0x3e3019521095678baa13826, 0x1af0184213b86ea95678826, 0x80147, 0x8eab9e2e2baa5484213826, 0x8f00886eab6a559e213802, 0x201947, 0x281327]⟩,
  ⟨7030571, #[0x4ba632a4ae180b488e635802, 0xcb01b8a3580a548f213802, 0x53019569280ada8d639802, 0x100947, 0x180327]⟩,
  ⟨7030573, #[0x32651972abb6a02a4a098d748806]⟩,
  ⟨7030574, #[0x4022a8ca1ed22da8263584e, 0x4021485a21b6a5584e088d6, 0x80147, 0x9094a1488301b8a35822da84e, 0x181327]⟩,
  ⟨7030627, #[0x14a909aa48b87008b74884aea802]⟩,
  ⟨7030634, #[0x14a90922e18e7008d62d8374887a]⟩,
  ⟨7032359, #[0xb2a8205936888874880aea802, 0xab94a548166a81348baa09842, 0x802c7]⟩,
  ⟨7032363, #[0x2ae5b80b488d66a802, 0xca5226a8d602802, 0x1489aa1480a008d6, 0x10096f, 0x180403, 0x5bba66a8d655aca02802, 0x28228f, 0x1301b861480a359566a802, 0x3833e3, 0x2ae04d22548166abaa02802, 0x12abb87488d6029aa14802, 0x504be3, 0x584267]⟩,
  ⟨7032365, #[0x3e299aaeb29aa5c8d602d2201826]⟩,
  ⟨7032366, #[0x100a82219522a9374885235822, 0x88aae529766abaab2d2220822, 0x802c7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part33Safe : Family 0 11 even13Part33 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part34 : List Profile := [
  ⟨7032462, #[0x6a9ce23b8a16aca2088aea822, 0x249667388ab2baae285a20822, 0x801c7]⟩,
  ⟨7033191, #[0x1584ac98420db6a16956c2922, 0x3260d84a5485a2d956c2922, 0x14e108860d95616922dab0a, 0x100947, 0x180403]⟩,
  ⟨7033195, #[0xd2e99463284ee18023c8d7488b6]⟩,
  ⟨7033197, #[0x9a94218aae318f20dd2235b6a, 0x9a88618b26ab8c635836dad22, 0x803e3]⟩,
  ⟨7033198, #[0x4025187a3c836328c6e18d7488b6]⟩,
  ⟨7033447, #[0x100b260da465484ac292348842, 0x326ab84ada83648b0a10d22, 0x3261584a4883610b6ac2d22, 0x100987, 0x1801f3]⟩,
  ⟨7033639, #[0x7ca0215a4610b8613d22c2826, 0x79a0300842c2b6b4888e13826, 0x80327]⟩,
  ⟨7033643, #[0x32692b6a39b0a028074882a, 0xd232b862d84e3980348b0a, 0x802af, 0xc9aae0286ec284edad223982a, 0x181203]⟩,
  ⟨7033645, #[0xf8aae3c80a54b0a0a9ab48806, 0xc9aae78882c2b6a01d226a82a, 0x80203]⟩,
  ⟨7033646, #[0xc9b8a518ca20b6ac28221684e, 0xc9aae7884221b0b4882ada84e, 0x80203]⟩,
  ⟨7033671, #[0x2936a15b8a80802, 0xda9aaab80280d22, 0x8024b, 0x12e1aae6a84a00d22, 0x1813e3, 0x1aae1a46c284a00d22, 0xe4e1b0a00d22, 0x2c284ee1d22, 0x38324b, 0xa30a12b8a, 0xd84ac2d22, 0x504a4b, 0x13a0348842, 0x3900280b8a, 0x686037, 0x70587b, 0x78422f, 0x8028b7, 0x8823a7, 0x1262daae6a84ac2b8600d22, 0x9891f3, 0x3936b01a4e80802, 0xa80213, 0x4edaa4eab80280d22, 0xb8b24b, 0x9aac2a4612d22, 0x30a0484ae2802, 0x68487b, 0xd8d0b7, 0xe0c84f, 0xc28029288e12b6a, 0x2db0a8088e, 0xa36a12b0a, 0x100f8f3, 0xe4daa4e80802, 0x111087b, 0x118f04f, 0x120ea13, 0x128c3a7, 0x126ab9aa12b0a23b6a00d22, 0x13931f3, 0x140a327]⟩,
  ⟨7033699, #[0xc9a4aab95212b0a2d92348802, 0xc9a4aab952398b648b0b48802, 0x801e3]⟩,
  ⟨7033701, #[0x7caae6a8b6e186e48b0a09d22, 0x51ba602a4a48b6a9386e09d22, 0x80327]⟩,
  ⟨7033702, #[0x326519e292aae09b6ac292210d22]⟩,
  ⟨7034935, #[0x5385605832a8aca38b0b48842, 0xaab88600902b0d22c2aca, 0x14e9982615842a8aca40d22, 0x100a6b, 0x1801f3]⟩,
  ⟨7034939, #[0xd29aac6a885635902b2d22008a2]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part34Safe : Family 0 11 even13Part34 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part35 : List Profile := [
  ⟨7035431, #[0x402539e66a88e54812c284348826]⟩,
  ⟨7035435, #[0x30a6a96e00acb4880a, 0xc280348aca029aa, 0xb28323580b489aa, 0x100a6b, 0x180267, 0x9981600b0ab29aa02d22, 0x282403, 0xa899acac280205d22, 0x12548026ab0a05d22, 0x403ac3, 0x2849e7, 0x5032af, 0x2ae53aca6a80a5bb0b48802, 0x152048bac2803489aa, 0x30a0c80ae1807489aa, 0x706a2b, 0xab80ac28326ad22e1806, 0x807a47, 0x886267, 0x905be3]⟩,
  ⟨7035437, #[0x40223b0a6a80a01826b2d22, 0x40202acac28322380621d22, 0x802a3, 0x53aaeb29aa2380ac282601d22, 0x1813e3]⟩,
  ⟨7035438, #[0x826ab0a0888f48aca, 0xc283348aca109aa, 0x8ba635882b2d22, 0x100887, 0x180267, 0x238d2099aa10b0ab2d22, 0x282403, 0x266799aa5d826c2aca10d22, 0x3832af, 0xe82e9aa08b0ab2d22, 0x18494f, 0x539e6208226aacac2d22, 0x5852af, 0x798266a88e10b0ab2d22, 0x6822af, 0x7062c7, 0x7843e3]⟩,
  ⟨7089389, #[0x7b9362ba820598a1dc8348826, 0x8c936058ce2ba8609c8348876, 0x80183]⟩,
  ⟨7100878, #[0x1c2ba85672866b18ee0a8b748c82]⟩,
  ⟨7100890, #[0xa88c2b18572087b488b6, 0x30aa320a2e6987b488b6, 0x80207, 0x2a2158c2b187a0ad23208b6, 0x181107, 0x3484e158ee1e82ab1d222dc82, 0x2821c3]⟩,
  ⟨7101326, #[0x1e6b09ca159768b93220d2208c82]⟩,
  ⟨7105351, #[0x248b748c821396a12802, 0xb606c621396b48802, 0x2af20d221388e12802, 0x10098b, 0x1802c7, 0x92d08ae1296b4884f20802, 0x28218f, 0x248aed0d232096a13802, 0x7b81a2dd220584f18802, 0x403987, 0x186d08ae0688e13c6348802, 0x504ac7, 0x5831e3]⟩,
  ⟨7114358, #[0x1861490a38a222eb66a282320d22]⟩,
  ⟨7119797, #[0x1467092e238b682c6348bc60987a]⟩,
  ⟨7122011, #[0x2628990e4d816a2c82338a348802]⟩,
  ⟨7122030, #[0xaa886a1b66488aea2c8348822, 0xaa84a339222baeef1a8a08d22, 0x801ef]⟩,
  ⟨7122038, #[0x43a8211893208e2a2b6748822, 0x14aee628862ba8a4dd22f1822, 0x80263]⟩,
  ⟨7129703, #[0x186d99aab3a66488bb2084b19802]⟩,
  ⟨7136101, #[0x14661b6720a324b8ba2387b48826]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part35Safe : Family 0 11 even13Part35 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part36 : List Profile := [
  ⟨7137335, #[0x382168160caeec8aae0689a38842]⟩,
  ⟨7137339, #[0x34aabb22bb902b381a28802, 0x266d0aab48902bb91228802, 0x803c7, 0x10244aaa06d22bb8a2c8802, 0x102bbb22e281a448a2aa802, 0x201917, 0x28110f]⟩,
  ⟨7137371, #[0x18eaa90e44b234881a30aee11802]⟩,
  ⟨7137383, #[0x18ee0a32c8992bb88602d2200922]⟩,
  ⟨7137387, #[0xf1b82abb2348aee5084a02802, 0x2c6d081a2b84abbd2200922, 0xaa84a5080b48b22bb802, 0xa4884ac881b48802, 0x2ae0284a06802c8d22, 0x201aab, 0x281153, 0x3009ef, 0x38018f]⟩,
  ⟨7137389, #[0x18e35b82abb2202942bbd2201826]⟩,
  ⟨7137390, #[0x18e8c9ee24b2264aef4888248822]⟩,
  ⟨7137395, #[0x18eaa90ec891348846bb81a38802]⟩,
  ⟨7137398, #[0x18ee0912c882f48942bb99238842]⟩,
  ⟨7144375, #[0x5184e2380e70b6ae980309d22, 0x1a88e229c2da8ba09ba709d22, 0x800b3]⟩,
  ⟨7145191, #[0x12623a42718862eba6dad2309802]⟩,
  ⟨7145319, #[0x61a02e988e21b6a2ec2600d22, 0x3a6daa422384a2ec2600d22, 0x36ae9a422e84b0984e00d22, 0x100923, 0x180127]⟩,
  ⟨7145326, #[0x14a42528ce12c622e82309d22, 0x52b6a2e84a5184ee982309d22, 0x80123]⟩,
  ⟨7146299, #[0x43a0632a2b188ba39c2600d22, 0xb29e239a06138ba00c0709956, 0x80103]⟩,
  ⟨7146391, #[0x206e99c32081613d220080e, 0x7641c622ec262282f4880e, 0x800b7, 0x2d8764189213c620bc274880e, 0x1811a7]⟩,
  ⟨7146395, #[0x5b90e69a2a1380318c2603d22, 0x22a13c62818ba0bd230980e, 0x4e1da03188ba0b80f09d22, 0x10087b, 0x180047]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part36Safe : Family 0 11 even13Part36 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part37 : List Profile := [
  ⟨7146397, #[0x8e80c62b38070982e7480e, 0x1061dc620482f098934880e, 0x801a7, 0x22a4288b188ba0bd230980e, 0x121dc62808bb48c260382e, 0x20186b, 0x2810a7]⟩,
  ⟨7148215, #[0x3a60288eda90a53c2622d22, 0x4642b6a939ca539f348826, 0x8000f, 0x8f20956389ca539f274802, 0x2464090a009f253c8272d22, 0x201857, 0x281043]⟩,
  ⟨7148455, #[0xa51a461e94f1884f0988e09d22]⟩,
  ⟨7148967, #[0x462749464d966558b609c26, 0x519d22d8264d9561dc26, 0x11880e1d88a598b748c26, 0x1009c7, 0x18007b, 0x29461db6a748524d82709956, 0x2821c3]⟩,
  ⟨7148973, #[0x1c2728b2338ca1dc624d82748c26]⟩,
  ⟨7149223, #[0x242529c61085215936dac2609d22]⟩,
  ⟨7149286, #[0x14a7194290936e9842dac2609d22]⟩,
  ⟨7149351, #[0x14a9194e51843188530984e09d22]⟩,
  ⟨7149355, #[0x24652a0214c622e84e39c2600d22]⟩,
  ⟨7149357, #[0x2e420c62538065182b09d22, 0xe9c268093655826, 0x1b10993609d22, 0x136e982655c26, 0x181463, 0x200947, 0x7b019469393655826, 0x30286f, 0x808ba219560182b09c06, 0x403973, 0x480247, 0xe98ce8088e01c2609d22, 0xe9c82239463480609d22, 0x6059e3, 0x680b, 0x7051e7]⟩,
  ⟨7149358, #[0x2462a9465388f1887a09c2613d22]⟩,
  ⟨7149751, #[0x3a60280e05ac28a8920088b48c82]⟩,
  ⟨7150135, #[0x2ca40ba653aa30984348826, 0x8a10242aca2ec2609d22, 0x48161baa22ec8348826, 0x10086b, 0x180057, 0x10f188ba04c261bac209d22, 0x420590e5381209ac320d22, 0x302857, 0x3821e7]⟩,
  ⟨7150139, #[0x3a69190b2094e05d2228802, 0x40c6309d22538a2a8802, 0x3948c26538c2, 0x522428c253c26, 0x1812c3, 0x53d2309aa228802, 0x28206b, 0xc205802a894f48c82, 0x38316f, 0x400857, 0x480013, 0x3a6b296f0990a0b94e30d22, 0x16ee9aca5390b098a200d22, 0x60580b, 0x6851e7]⟩,
  ⟨7150231, #[0x2ca159062ec26228034880e, 0x22a1dc622ec260b80e22d22, 0x8010f, 0x3a62eaca41d230988a03802, 0x10a438ba8a81720d2222802, 0x2019e7, 0x2812c3]⟩,
  ⟨7150235, #[0x43aca4192a1580f098022ed22, 0x43aa2158a24a8168bc8348802, 0x802c3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part37Safe : Family 0 11 even13Part37 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part38 : List Profile := [
  ⟨7150237, #[0x8e72c6309a2e1a8c34882e, 0x2a2728161ac820ba2e30d22, 0x80247, 0x1223a2f1886a72c2603d22, 0x22a1d80e22c2624c620bd22, 0x20190f, 0x2810b3]⟩,
  ⟨7150379, #[0x24678ba68181613c822e80239d22]⟩,
  ⟨7150471, #[0x2dba67084e24c820580f48802, 0x7ba2a1588a2e80f2081748802, 0x80207]⟩,
  ⟨7150475, #[0x16e138b615c260080e8bd22, 0x3a6b0a2a01c82688ba0ad22, 0x801e7, 0x7ba2a4a8560580e2ec8348802, 0x181207]⟩,
  ⟨7150477, #[0x206a8a2a34ba62488201c820ad22]⟩,
  ⟨7150478, #[0x206919c2e984e249772088208d22]⟩,
  ⟨7150759, #[0x9894a148b221d2309aca4d802, 0xe99665289222aca10c2609d22, 0x801c7]⟩,
  ⟨7150765, #[0x2c253ba69880a3380605d2320826]⟩,
  ⟨7150891, #[0x3a698a2a05ac2029363980320d22]⟩,
  ⟨7150983, #[0x70ac2158162d93720d220080e, 0x68a06599362dc630980e00d22, 0x801cb]⟩,
  ⟨7150987, #[0x59ac2348562d93600c834880e, 0x599a2819362dc6203c2600d22, 0x801cb]⟩,
  ⟨7150989, #[0x2628aba6b0892348062082b20d22]⟩,
  ⟨7150990, #[0x8aac2158d23293608c8220d22, 0x339c2818ca4dc6220c2608d22, 0x801cb]⟩,
  ⟨7151011, #[0x1c652ba6988e6058b64dd2320802]⟩,
  ⟨7151017, #[0x71a621dc622d9360ad2239c26, 0xe9a8234876398b748c824d82a, 0x801c3]⟩,
  ⟨7160679, #[0x14661b6a48a4ae984a938bb48802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part38Safe : Family 0 11 even13Part38 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part39 : List Profile := [
  ⟨7160686, #[0x122519e2abb6a09a4a9387a2ed22]⟩,
  ⟨7162766, #[0x2062c9c2e99762493320d223b822]⟩,
  ⟨7176887, #[0x12090ae9906f095622802, 0x23ba6bb89a2280ef0802, 0x80087, 0x8e0480e4590a26bc6e9802, 0x18136b, 0x3c204c8241ba60291655802, 0x8f2086ae9b662680a09916, 0x3028e3, 0x3820b3]⟩,
  ⟨7176935, #[0x3a4ed98ba74ba65089a0088a, 0xda80a2388674bc6e988a0089a, 0x80187]⟩,
  ⟨7177141, #[0x10a22b6a2e9c223c061ebc655826]⟩,
  ⟨7177677, #[0x1c61cb6ae8982a288af18820ad22]⟩,
  ⟨7177927, #[0x482e9b662c88a0380258d22, 0x3a690bc62e8121296200d22, 0x801c7, 0x6188a12b6a2eba6f196348802, 0x1811eb]⟩,
  ⟨7177958, #[0x93ba6d98b20888b48886, 0xf1ba6888ba4c82348886, 0x801c7, 0x482e9872d9942228b348826, 0x181167, 0x61966228badaba621bc748822, 0x28214b]⟩,
  ⟨7178807, #[0x9205ba602a2abb8e29395600916]⟩,
  ⟨7192941, #[0xd9aae83b82188d651d2231826, 0x2eb189460182ae080a35d22, 0x188c683b825082635d22, 0x7a1421e827488d6, 0xe09460282b488d6, 0x201883, 0xae08860c92f488d6, 0x302923, 0x381153, 0x400b67, 0x4800cb]⟩,
  ⟨7193191, #[0xdaaaee09aa93d221283248842, 0x92952e98862e92216a4e26802, 0x80187]⟩,
  ⟨7193318, #[0x18692c8221b6222c06238ba26822]⟩,
  ⟨7193445, #[0x366ab9472092e788ba1e88f48826]⟩,
  ⟨7194679, #[0x3216aae21ac62690210c82, 0x11aea16aae38ac720802, 0x5b05a24a6638842f1aae, 0x100953, 0x18038b, 0x3301ac655a2b2088640842, 0x2f0188720956b19028a842, 0x30290f, 0x382367]⟩,
  ⟨7194683, #[0x1018c255aeeb1846008d6, 0xbb90245ac6ab8d628802, 0x8038b, 0x40c0628aee558d600ac6, 0x40d22ba8a200ac6ab8d6, 0x201953, 0x28110f, 0x36301aee40ac6558d628802, 0x40c0628aee8a95600ac6, 0x7a10228c0600956b18d6, 0x484153, 0x50390f, 0x583367]⟩,
  ⟨7194909, #[0x366e9a0eb18d669d22328062082e]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part39Safe : Family 0 11 even13Part39 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part40 : List Profile := [
  ⟨7195175, #[0x16aaf2089a099aa23842, 0x54a4e6a816ab85a09842, 0x8038b, 0x5a6a8baab8032089a, 0xa4e09aa1695600c82, 0x201ba7, 0x2ac7, 0x3013c3, 0x4822e9aa23aae1689a04802, 0x403363, 0x483b67]⟩,
  ⟨7209911, #[0x7090a23c4348baa, 0xd91c22390b20d22, 0x80423, 0x42223baa808b74890a, 0x18100b, 0x13c42708baeaa12, 0xaa1c213c822ed22, 0x302c23, 0x1199c2138baeaa12, 0xaa1c213c822ed22, 0x484423, 0x503947, 0x582103, 0x26908c82239c348802, 0x32508c8213d2270802, 0x706903, 0x23c232090a7081200d22, 0x807947, 0x886043, 0x2691088eea9c348826, 0x1108b748a02ea826, 0xa94822ea0209d22, 0xa8a423, 0xb09847, 0x9a08f08c827080e00d22, 0xc0b843, 0x703843, 0x26908c834880e009c2, 0xd8b043, 0xe0d0e3, 0xe8c903, 0xf09087]⟩,
  ⟨7210727, #[0x529c66b85290c23208022ed22, 0x128526b93690c232083610d22, 0x80127]⟩,
  ⟨7210807, #[0x1ae3c852138ba78c229080320d22]⟩,
  ⟨7210811, #[0x121490a3c8ba909e30880320d22]⟩,
  ⟨7210855, #[0x14a6b8521384a908bb0880320d22]⟩,
  ⟨7210862, #[0x1223c98633a022e87a0dc2320d22]⟩,
  ⟨7211483, #[0x8a4232080748836698b6, 0x1088072080e2dd220d9a6, 0x800f3, 0x1c20180f109a60dc262dd22, 0x18110f, 0x10880232c83489a6138b6, 0x1088072080e0d8b7489a6, 0x3028f3, 0x10880e1d982138b720d22, 0x1c420d80e69c27488b6, 0x48402b, 0x50390f, 0x582107]⟩,
  ⟨7211835, #[0x10e048f2428cb08a022e80320d22]⟩,
  ⟨7211891, #[0x2ce8184b19c8211802, 0x7a128162ed2320836, 0x80423, 0x1a817208f34898a2e836, 0x181147, 0x10a628f2059862e80320d22, 0x28210f, 0x42c2320a0204d22008ba, 0x21240a03198bb20802, 0x1613a022ec8348802, 0x484423, 0x503943, 0x58f320d2213a022e802, 0x601013, 0x6858e7, 0x703127]⟩,
  ⟨7211927, #[0x2064389241c222d80213c834880e]⟩,
  ⟨7211931, #[0x110c260480e80d22428ba, 0x80c421380f098ba0bd22, 0x8010f, 0x43a0642c8203d220a812, 0x110c266984e03d222e82e, 0x201847, 0x281107, 0x10e42c2200a0204c8203d22, 0x1a213c2200c82808ba03d22, 0x403847, 0x483077]⟩,
  ⟨7211933, #[0x8e1ea022e90a0480f0882f20d22]⟩,
  ⟨7212263, #[0x522198a52c22988364dc8210d22]⟩,
  ⟨7212269, #[0x865c94a6293708a621883720d22]⟩,
  ⟨7212347, #[0x438f2518b70893748c82a0802, 0x2dc22528e748c8200a82, 0x108c8239d22a0802, 0x9a017208e748802, 0x1810cb, 0x422518a320d22a0802, 0x282047, 0x300a07, 0x2063380a4dc42a0d2309802, 0x403903, 0x480053]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part40Safe : Family 0 11 even13Part40 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part41 : List Profile := [
  ⟨7212395, #[0x108d2320936988b612802, 0x51c4309a834880212936, 0x800cf, 0xcf089372080b48a620084a, 0x18114b, 0x33a06a09370884a0280348c82, 0x282053]⟩,
  ⟨7212445, #[0x1728180e338624dc227182f48c82]⟩,
  ⟨7212473, #[0x3987a9882e2dc2348c8271936, 0x39a620b8b61dc227193748c82, 0x80173]⟩,
  ⟨7212487, #[0x2067bd2320816038364d8b6, 0x206059c348c82038b600936, 0x801c7, 0x1c62d98308d232080203936, 0x16660c222d80e4d80348c82, 0x201853, 0x2811a7]⟩,
  ⟨7212491, #[0x20660c2348c824d836038b6, 0xa0c4200c26129a748936, 0x7180e609371080309d22, 0x1009ef, 0x18018b, 0x1ea0660c22038364dd23208b6, 0x282167]⟩,
  ⟨7212493, #[0x172629828180e4dc221883748c82]⟩,
  ⟨7212494, #[0x526298281a824d8230888348c82]⟩,
  ⟨7212599, #[0x526b94a2e8e308a8200c8288d22]⟩,
  ⟨7212603, #[0x524d8cf0894a28a8320a2348802]⟩,
  ⟨7212647, #[0x1ee0488e21c22888baa0c8348802]⟩,
  ⟨7212654, #[0x1ee4c886238bb08a22a082320d22]⟩,
  ⟨7212659, #[0x520494a42c229084a2ec8348802]⟩,
  ⟨7212662, #[0x10e6b8e2238baa0c228882320d22]⟩,
  ⟨7212701, #[0x172228ce2e9c603c221dc834882e]⟩,
  ⟨7212743, #[0x1ae22c23208ba03d221d836, 0x2826088b1084b098ba00d22, 0x8018b, 0x7b9af0888e2280f2084348836, 0x181167]⟩,
  ⟨7212750, #[0x18a7b88a2488ea0c2208c8220d22]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part41Safe : Family 0 11 even13Part41 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part42 : List Profile := [
  ⟨7212764, #[0x1626290e4da4220c221d83720d22]⟩,
  ⟨7214647, #[0x26a79c225388f208e348802, 0x1253c2223a432084348826, 0x8000b, 0x286f0888e4d90a9082720d22, 0x1811af]⟩,
  ⟨7214651, #[0x1308a42538525290a28c8200d22]⟩,
  ⟨7214710, #[0x9184b0893652a6a10c820dd22, 0x26a53c229184223c8209d22, 0x14e38c2223a43208420dd22, 0x100927, 0x180143]⟩,
  ⟨7214887, #[0x14a6ba4253c22108532084e09d22]⟩,
  ⟨7214891, #[0x9187a80c222e84f2082b488f2, 0x7887a90c223c8ba0ac8213d22, 0x800cf]⟩,
  ⟨7214893, #[0x14a32c223394e01c8348826, 0x26a2394e338d32080748826, 0x80243, 0x2e4518ca53c232080748826, 0xb01bc232093609d22, 0x13621c421bc2632d22, 0x282173, 0x218ba90c420182b09d22, 0x38326b, 0x4018b7, 0x48100b]⟩,
  ⟨7214894, #[0x14b088ca53887208234884e, 0x26a23886538d3208234884e, 0x80243, 0x8e2e86e90c23208274884e, 0x20221c422e82232c274884e, 0x2018cf, 0x2810ab]⟩,
  ⟨7214902, #[0x1ae5284214a425384f0882720d22]⟩,
  ⟨7214906, #[0x90c2213c834886e0a8f2, 0x9a8d213c821b8f34882a, 0x801e7, 0x28e28a4213c220ac821ba12, 0x1810ab, 0x78a423c8bb0887a1382b20d22, 0x2820cf]⟩,
  ⟨7215671, #[0x1089022eac21ba6b20a4609d22, 0x1e7088420494e09ac320d22, 0x1e61081609ac25381320d22, 0x100857, 0x18010f]⟩,
  ⟨7215675, #[0xd2159029aa4628ac25380320d22]⟩,
  ⟨7215734, #[0x6194f088264cac29ac8210d22, 0x40c229194e09ac29a84320d22, 0x80143]⟩,
  ⟨7215915, #[0x422a88121bc834882a2e8e6, 0x42291a0213c820a8ba39d22, 0x80207, 0x2029184e058e6008bb20d22, 0x1e605a06138e62ec8200d22, 0x2019e3, 0x2811ef]⟩,
  ⟨7215930, #[0x10e51aa23cc224c86e0a8bb20d22]⟩,
  ⟨7215986, #[0x1e2519023cc229187a0d8bb20d22]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part42Safe : Family 0 11 even13Part42 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part43 : List Profile := [
  ⟨7216183, #[0x4229a94a6b846538e2a080320d22]⟩,
  ⟨7216187, #[0x4229a94a40a82538cf208a348802]⟩,
  ⟨7216238, #[0x1ee50c226293620ac208a6320d22]⟩,
  ⟨7216246, #[0x10e50c22628264dac29884320d22]⟩,
  ⟨7216427, #[0x26a52c223284e398b653d2200c82]⟩,
  ⟨7216442, #[0x52818e7088b6a082e4dd232086e]⟩,
  ⟨7218413, #[0xc6339728c88263c82aa8760dd22]⟩,
  ⟨7218487, #[0x46625c2689a12388b682802, 0xe22da2708d222594682802, 0x8001b, 0xb6259365ac2651a2684802, 0x3c8b65a8974880289c26, 0x38c422da0a89c2684802, 0x282467, 0x301887, 0x381053]⟩,
  ⟨7218535, #[0x467208b61384a63a1282802, 0x6b82663d221e84f10a0a, 0x6ba320998f488964d87a, 0x100a27, 0x18001b, 0xa1c664d8b612c826396a84802, 0x282143]⟩,
  ⟨7219437, #[0x867bc222b92320aaa6287748836]⟩,
  ⟨7219571, #[0x6390e448e720d222d84e82802, 0x590e818b612d2213a0b20802, 0x80143]⟩,
  ⟨7220279, #[0x422b3a2611a8f208e298802, 0x42289847209ae38d2298802, 0x80093, 0x6bc423894a11c2698a2600d22, 0x18110f]⟩,
  ⟨7220283, #[0x524dc2252a2720a6233d2228802]⟩,
  ⟨7220315, #[0x18e3184a33aaa11c8348802, 0x10e05aab4884a33802, 0x1628acf10aaa33802, 0x100c67, 0xd28c211a63108ceb3802, 0x2018c7, 0x2803ab, 0x44205d22a08ce008a2, 0x1108a200a8206d22, 0x2aac4233846, 0xf81180233c42, 0x504a63, 0x58434b, 0x60398f, 0x58c628803108cea0d22, 0x706937, 0xc612aaa638ce1180320d22, 0x807913, 0x883287]⟩,
  ⟨7220327, #[0xa1c22aa84a2bc8252d2248802, 0xa198b0888720a625292200d22, 0x80093]⟩,
  ⟨7220331, #[0x28708922aa8ce52c82128af48802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part43Safe : Family 0 11 even13Part43 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part44 : List Profile := [
  ⟨7220333, #[0x28624c224898a9894b2082618d22]⟩,
  ⟨7220334, #[0x2870898a98d224888320822, 0x2868c976098ce98c8219d22, 0x80093, 0x21936628ae5da825282320d22, 0x1811ef]⟩,
  ⟨7220339, #[0x5289c22aa9ae2b94b208e348802]⟩,
  ⟨7220342, #[0x34b088366ba6238acf20842, 0x870898a408aea0d2208c82, 0x80053, 0x50c22628ae38a825282320d22, 0x18110f]⟩,
  ⟨7220397, #[0x422a0ace59a8f2088a1d826, 0x232a0817208ce09d2222876, 0x80093, 0xaa8ce0288b209c60587609d22, 0x1811ef]⟩,
  ⟨7220429, #[0x18e5c8c6aa98b20d2220876, 0x2aa628c60588320d221d836, 0x80287, 0x8caaa058ce22c8220d220d876, 0x181183]⟩,
  ⟨7220453, #[0x1825ca8262c224dc822b82748876]⟩,
  ⟨7220457, #[0x1ee59c223393603c822b83748876]⟩,
  ⟨7220460, #[0x1ee59936338af08a83208261dd22]⟩,
  ⟨7220503, #[0x14c2698897488b64d9123c802, 0x989ae448470989613d223c802, 0x80287]⟩,
  ⟨7220531, #[0x2865281651a0a389122dd2320802]⟩,
  ⟨7220551, #[0x69c27198b65aa124d89612802, 0x8281b198b61384a05a1225802, 0x80287]⟩,
  ⟨7220579, #[0x286819ae5ac221293602d2320802]⟩,
  ⟨7220677, #[0x59d2309896038764d8b6, 0x59ace03c661d9362dc82, 0x8018f, 0x1c2038164d8b748c821d836, 0x181287, 0x599830880f20d224d8b61d836, 0x2821a7]⟩,
  ⟨7222327, #[0x1126b9f2b8c829aaaa3884748802]⟩,
  ⟨7222331, #[0x112b8902338d29aaab208a348802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part44Safe : Family 0 11 even13Part44 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part45 : List Profile := [
  ⟨7222382, #[0xce63882b892320822aad22, 0xc615852b88ae08c82aad22, 0x800d3, 0x31a8620b025098e08aab20d22, 0x181233]⟩,
  ⟨7222390, #[0x112a19f2508aec08e2aac8208d22]⟩,
  ⟨7222567, #[0xc094f08a6a1384320d225a826, 0xc0a26519f24d8432096a09d22, 0x80057]⟩,
  ⟨7222582, #[0x14f108e22d9465aa1309822, 0xf31084e2d9474896a08c26, 0x80287, 0x1486e138b6519f282c8209d22, 0x18114b]⟩,
  ⟨7223351, #[0x10894f20a6a38aa211d22c0802, 0x159f253847208e200aa2c0d22, 0x8010f]⟩,
  ⟨7223355, #[0xd21594e9a90320aa228b0348802]⟩,
  ⟨7223406, #[0x422539ee218ae48aa208c82c0d22]⟩,
  ⟨7223414, #[0x422539429a82ea88e320b0210d22]⟩,
  ⟨7223666, #[0x26a5dac215a0a3886e2d82f48c82]⟩,
  ⟨7226215, #[0x423209860d84b4888e2d87a, 0x24ae1986ea84b488022d942, 0x80147, 0x92b260cc8212922ab8b61ed22, 0x181127]⟩,
  ⟨7226222, #[0x1223c9467883709aaee18b61ed22]⟩,
  ⟨7228007, #[0x3866aa66eaaae12d2204842, 0x3866aaaf09a661281210d22, 0x801ef, 0xe1886999220daae62baa10d22, 0x181017]⟩,
  ⟨7228014, #[0x1ee12c82ab9ab4893299842, 0x1ee0d89235932ab84299d22, 0x80387, 0x318865488e0d98aea842abd22, 0x181177]⟩,
  ⟨7228110, #[0x2c67ba4a589ce22c826288348822]⟩,
  ⟨7229806, #[0x4222186e5483631b0ac98cb488b6]⟩,
  ⟨7230247, #[0x51c4253b0a10a462382613d22, 0x5194f108429188e09b0a13d22, 0x801f3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part45Safe : Family 0 11 even13Part45 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part46 : List Profile := [
  ⟨7230251, #[0x20234aaee19aac28062d8f34882a]⟩,
  ⟨7230253, #[0x20234b2620a4710b0a6a82a01d22]⟩,
  ⟨7230254, #[0x20308b2679887208b61e82a13d22]⟩,
  ⟨7230310, #[0x80b2692c4291b0a1082648d22, 0x929e2ab886e19222d822c2d22, 0x80147]⟩,
  ⟨7231543, #[0x2c61583238b0a1baa211d22, 0x12094e108e348aa2, 0x1a838c8210d22, 0xe210aa320d22, 0x1812eb, 0x200ac7, 0x2c62180240c82a8d22, 0x302817, 0xcc82118923886f48aa2, 0x403a67, 0x480423, 0x9202aae0986f20902b0d22, 0x2aae219021bac320d22, 0x980a15a661b902a8d22, 0x686387, 0x705a6b, 0x7851f3]⟩,
  ⟨7231547, #[0x26653b0a15902a880228d22, 0x102b1c8228802a8d22, 0x5aa2e1d2228802, 0x4c2a2e1803488a2, 0x181103, 0x200c27, 0x359029ab86008a348aa2, 0x302a67, 0x380423, 0x43952b18d640856008a2a8d22, 0x4840d3]⟩,
  ⟨7231598, #[0x15ac67b82662c82a892210d22, 0x7ba66248266292320aa210d22, 0x80423]⟩,
  ⟨7231606, #[0x4229a82e50ac6a8c82628e348842]⟩,
  ⟨7232039, #[0x1595253aa223b0a09d2210812, 0x9a856a880a23c821b82748812, 0x801f3]⟩,
  ⟨7232043, #[0x2ae6a8bac281348802, 0x15c8200d22b0812, 0x292c29180320d22, 0x100aaf, 0x18014f, 0x99aa215b0a048ba00d22, 0x282153, 0x8a4826a8162e81348802, 0x35952058026a8ba04d22, 0x403a67, 0x483423, 0x26ab1c423580a6a80348812, 0x5831e7, 0x6050d3]⟩,
  ⟨7232045, #[0x1108ba9a9aa3588e9182748806, 0x9a80aab9ab2086e2382604d22, 0x800d3]⟩,
  ⟨7232046, #[0x24aa27bc42358822382348932, 0x9a94e799aa23c822082348932, 0x80423]⟩,
  ⟨7232102, #[0x1f26a94eaba6a23c824c82748842]⟩,
  ⟨7233847, #[0x3863cc265180ad096a44d2213802]⟩,
  ⟨7233895, #[0x110a0aba81ad0d221280a48802, 0xc9896098b60696a8c87b4884e, 0x8018f]⟩,
  ⟨7233907, #[0x42251b265ac82d084e1280b48802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part46Safe : Family 0 11 even13Part46 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part47 : List Profile := [
  ⟨7235639, #[0x2aa9981a09b4244d2240842, 0x1aaa95209b42ba90348842, 0x80423, 0x43aaaba832c881b4891238842, 0x181097]⟩,
  ⟨7235643, #[0x10e54912aaaeac881a40d2228802]⟩,
  ⟨7235675, #[0x386d0aae9981b4884601836, 0x4ae1aaec88061181b48836, 0x8010f, 0x43aea9998a3081aaa84748802, 0x181423]⟩,
  ⟨7235687, #[0x18ee19ee06aaec884a0dd2248842]⟩,
  ⟨7235691, #[0x482ab80a12d22c880650836, 0x482bab2250aaa02d2212802, 0x80423, 0x482d0aae2b84a50d220d806, 0x482abb221280a5080748836, 0x2019ef, 0x28118f]⟩,
  ⟨7235693, #[0x18ee18d67b942ab882c883748806]⟩,
  ⟨7235694, #[0x18ee19ee35aae21b224883748842]⟩,
  ⟨7235699, #[0x26643c42baaaa6284606d2238802]⟩,
  ⟨7235702, #[0x18e25ac650aaeea98a0d8e348842]⟩,
  ⟨7235804, #[0xb18ea22b427396218c8348836, 0x2c62bb42588ee19c8348836, 0x18e319623b862c8c820dd22, 0x10090f, 0x180423]⟩,
  ⟨7235820, #[0x18eb1c42608eeea98a488620dd22]⟩,
  ⟨7237687, #[0x11309952aa80a21ae2d0d2200902]⟩,
  ⟨7237691, #[0x11234aaa5481ab8b4240d2228802]⟩,
  ⟨7237742, #[0x5383221c82ab842b8b4248d22, 0x6384a31c820daaa10b4250d22, 0x80423]⟩,
  ⟨7237750, #[0x53886ab8960db0240842c2d22, 0x1f2aa8860d90320842d0d22, 0x86aa8960d90210b02c2d22, 0x10098f, 0x180423]⟩,
  ⟨7237927, #[0x7cb8651b0a1b8b74896a0984e, 0x159f29ac821b8b609d221396a, 0x80327]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part47Safe : Family 0 11 even13Part47 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part48 : List Profile := [
  ⟨7237942, #[0x10889651b0a1b96a138262dd22, 0x9a9f24488613c82088b65ad22, 0x80327]⟩,
  ⟨7237990, #[0x8cae28289621b0b48822488b6, 0x53ae221aae258222db0a48d22, 0x8018f]⟩,
  ⟨7238002, #[0x3269a8567c96a38c822d86e0dd22]⟩,
  ⟨7387319, #[0xbb06ca9ca5381abb8e340842, 0x7c83a039ca24902caaee10d02, 0x80107]⟩,
  ⟨7387367, #[0x4ac18926480aca9ca00aee48d02]⟩,
  ⟨7395895, #[0xbad88e20081654aae26ce2, 0x8e2e80238aaec195226ce2, 0x8010f, 0xba928f600902ab95226ce2, 0xf692846008560495226ce2, 0x2019e7, 0x2812c3]⟩,
  ⟨7396443, #[0xd8a664d8563581628aef40802, 0xd8a624d8163585628d0200aee, 0x801eb]⟩,
  ⟨7400539, #[0x2627ab4244936068a2bb81740802]⟩,
  ⟨7411431, #[0x16603936729f22c856daa4e00d02]⟩,
  ⟨7420087, #[0xab094ed180e0588ab281a00d02]⟩,
  ⟨7428663, #[0x1e62ea2a9285693902008f654d02]⟩,
  ⟨7428667, #[0x428122e8d6ab816548023dd02, 0x122e80235856928f654d02, 0x611a4a358323daca15d02, 0x100ac7, 0x1801e7]⟩,
  ⟨7431531, #[0x34613b6a8280a6384b40802, 0x3e4128aec8d02, 0x3e812b226380a, 0x10085b, 0x2d02638cada84a, 0x201aaf, 0xf9502c882a, 0xfa00ada82a, 0x38305b, 0x22602b6a00d02, 0x4840d7, 0x140a0a1280ada802, 0x5852af, 0x602833, 0x2ae1284e2bd02c8802, 0x4244d84a2b802c8d02, 0x7870cb, 0x8068c7, 0x880053, 0x3463584edaa0a028e740802, 0x20a39a26da80b40802, 0xa0601b, 0x42439a0a89b2340802, 0x232138e682b2340802, 0xb8b123, 0xc0a8c7, 0xc89853, 0xd09147]⟩,
  ⟨7432987, #[0x10eb18d6aba6e138a200d02, 0xba068160091230d02, 0x24e828a29280244d02, 0x100ae7, 0x6ca4e7880228a4aabd02, 0x20190f, 0x2801a7, 0x1b2939e2b2a4aab80228d02, 0x4e28802aba6f40aca, 0xd628aae13a6e00d02, 0x48422b, 0x6c8d600aae28a4ab2d02, 0x5851a7, 0x60396f, 0x683343]⟩,
  ⟨7433773, #[0x2668aa86068baab8960582601d02]⟩,
  ⟨7434966, #[0x2e67c96273b6a2284a938bb40822]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part48Safe : Family 0 11 even13Part48 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part49 : List Profile := [
  ⟨7443127, #[0x246218ba409ca269f2bb802cace2]⟩,
  ⟨7444663, #[0x22af090e11aee2195622802cace2]⟩,
  ⟨7445047, #[0x919f2e884626b2abb8e200916, 0x79b06118563d802bb89a93916, 0x80093]⟩,
  ⟨7445143, #[0xe89f2b28462285603a4e00d02, 0x43bc211aee038562280226ce2, 0x802c3]⟩,
  ⟨7447477, #[0x10a2280e299122587af0a4f4083a]⟩,
  ⟨7448759, #[0x2e609bc2b281aca88a55842, 0x2e6f088a1181ab280255b2a, 0x80107, 0x8a8860288abbbc200ce255b2a, 0x18110f]⟩,
  ⟨7450807, #[0xe272bc211b2a55ce225802, 0x8622846ca95600ba338896, 0x80307, 0x862c90225ce2f0b2a55802, 0x861194e22b2a5589600ce2, 0x201b07, 0x2812e7]⟩,
  ⟨7450843, #[0x1caa9b2a318a2bb81af090740802]⟩,
  ⟨7450855, #[0x2a6b984a2b81af0b2a2580340922]⟩,
  ⟨7450861, #[0x2a62c9ca2586ef081aca92209d02]⟩,
  ⟨7451287, #[0x2e2c1b46068ba4188a2580f40802]⟩,
  ⟨7451317, #[0x2e691bc222912938a6258261ad02]⟩,
  ⟨7452727, #[0x22a438929bb2abb956118e200ce2]⟩,
  ⟨7452731, #[0x2a65390e9bb2abb902068a340802]⟩,
  ⟨7452823, #[0x2e68abc2ca8961188a06d0203802]⟩,
  ⟨7452839, #[0x22abbba2ca886558160280222ce2]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part49Safe : Family 0 11 even13Part49 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part50 : List Profile := [
  ⟨7452851, #[0x2a67294e7caeeca846068e340802]⟩,
  ⟨7452853, #[0x2e6c18962488a5586e29b2a09ce2]⟩,
  ⟨7452854, #[0x1ca5d892258e2ca95738842, 0x3a5d89638892ca95610ce2, 0x802e7, 0xb9a6e24846ca8963882255ce2, 0x18122b]⟩,
  ⟨7457335, #[0x26624b620281638aee00ce226aae]⟩,
  ⟨7459383, #[0xc18ba3d85a15aee408029389a, 0x16856f086e3d83255902bba4e, 0x80247]⟩,
  ⟨7459510, #[0x74b8211b6a38822159f226a4e, 0x46e089a38aee7c9ce93822, 0xe2e084615d0254822939f2, 0x10090b, 0x180247]⟩,
  ⟨7460919, #[0x2c6a990e0c81626856bb84238ce2]⟩,
  ⟨7460923, #[0x306e08d640aee15d02008a2, 0x2a635b8240803408a2bb856, 0x800d3, 0x26605b62008a2bb8d740856, 0x26643802058a2bb956158d6, 0x201aa7, 0x2812c7]⟩,
  ⟨7461046, #[0x2a699b820baee5d89a3885738842]⟩,
  ⟨7461399, #[0x3c279a6615812bb8463dce226802]⟩,
  ⟨7461415, #[0x2c6a8856048160289a548f600ce2]⟩,
  ⟨7461427, #[0xd8a4a5395615846548e200ce2, 0x43a4a8a95293856118e200d02, 0x802c7]⟩,
  ⟨7461429, #[0x2c6d8a4aab9520289a099021ace2]⟩,
  ⟨7461430, #[0x2c6a8b625d82e159522684238ce2]⟩,
  ⟨7461526, #[0x2c2e09f2b2846158ef3888a26822]⟩,
  ⟨7481819, #[0xc6848a21e83644be663ce2, 0x4460dce201912828ae, 0x7b3883a84a0a13912, 0x1009a7, 0x68a28287a0d91263d02, 0x2018f3, 0x280183, 0x3ca0a2b8161387b11ce2, 0x1e84e2883b11a0a63ce2, 0x40382b, 0x480107, 0x503163]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part50Safe : Family 0 11 even13Part50 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part51 : List Profile := [
  ⟨7482599, #[0x1ae48a820998e8cbe6ea94a10d02]⟩,
  ⟨7482605, #[0x8aa0be65286209d02ea816, 0xef994a188168c83b40baa, 0x801c7, 0x21a624da8e0da3205baa18c46, 0x181183]⟩,
  ⟨7482683, #[0x524d94aa081a9b8a2a380311912]⟩,
  ⟨7482731, #[0x122a18ce8298e3ca3202ce200c46]⟩,
  ⟨7482823, #[0x1a6a0a324d816ea83a3c89740842]⟩,
  ⟨7482827, #[0xcea1a0a05a32318f22b80338c46]⟩,
  ⟨7482829, #[0x262339368c8f2258160dbaa18d02]⟩,
  ⟨7482830, #[0x206a18ce31a0a5da320888311ce2]⟩,
  ⟨7485803, #[0x13a6a058f282a320080b11ce2, 0x12aa215816c0be600b0b4080a, 0x80147]⟩,
  ⟨7489339, #[0x51852c98a2a38d711802aba4a, 0x519363da8e028d71180292aae, 0x80103]⟩,
  ⟨7493175, #[0x26a6b94a538e211aae00ce292c46]⟩,
  ⟨7493179, #[0x88a46c98533885628a4b11802, 0x888ce4094aabce22880292c46, 0x80137]⟩,
  ⟨7493235, #[0x9a9aec9aae9284b3884711802, 0x6b952c98e2c2846ab80292d02, 0x80127]⟩,
  ⟨7497019, #[0xc98ce30ce289c469b80aab802, 0x3c8ce3284e02ce29bc4644802, 0x80053]⟩,
  ⟨7497067, #[0x52c98ce1384b3898e02802abc46]⟩,
  ⟨7500139, #[0xb8b8663b420184a0a80aabd02, 0x326138e738b42ab80202c46, 0x142018f338836d080aabc46, 0x10094f, 0x180147]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part51Safe : Family 0 11 even13Part51 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part52 : List Profile := [
  ⟨7500855, #[0xd0b86b881a40a6e09aaf40842, 0xd081ae1a269b84638d0200aae, 0x8014b]⟩,
  ⟨7500859, #[0x26a53ae233903388d2ab8a311802]⟩,
  ⟨7500891, #[0x26a898cec9ce2308d211aaf11802]⟩,
  ⟨7500907, #[0x1a48b86b8d0200aae, 0xcf38922b8c4600aae, 0x80343, 0x50a8e4da8602c4600aae, 0x18114b, 0x28738b021292202802abc46, 0x28214f, 0x33ae23484a488af3880311aae, 0x38326b]⟩,
  ⟨7500915, #[0x26a53ae26b8467cce238aaf11802]⟩,
  ⟨7507655, #[0x64982f988a0d8f605a8a10d02, 0x71982228f6058bb11a8b38802, 0x8018b]⟩,
  ⟨7510583, #[0x8602aa2538169a81200b2b11ce2]⟩,
  ⟨7511131, #[0x4da6ab098a05857388a311802, 0xb0a6a34992f98460084a15d02, 0x802a7]⟩,
  ⟨7513549, #[0x4b9660687af9d02a283a2098e, 0x6492ef98ce1e8820aa8b4098e, 0x801c3]⟩,
  ⟨7516525, #[0x1c94602922c2be6c1a3209d02, 0x1c9422b92ec2be609b068cd02, 0x802e3]⟩,
  ⟨7517275, #[0x2e29aaa7388d2159361284711802]⟩,
  ⟨7524919, #[0x362c99522180a92aae4089a00ce2]⟩,
  ⟨7525467, #[0xc2b264584a1c8d31185611836, 0x32601856c191635c460d846, 0xa9b26158d235c4600846, 0xc2a2c4600b06118d6, 0x3261c8560dc4635846, 0x201aa7, 0x2810c7, 0x30085b, 0x380363]⟩,
  ⟨7525911, #[0x3b13626846aba4a00ce2, 0x2224d84692aaf38802, 0x2eeab8467c93626802, 0x10085b, 0x1801eb, 0x1ea88aae3dce211a4b11802, 0x282383, 0x7a93611aae26ce292802, 0xe1a42a28129284626802, 0x403a8f, 0x2049af, 0x503363]⟩,
  ⟨7529563, #[0x3aac9a26168ce30aae6384711802]⟩,
  ⟨7537591, #[0x10a3d88e228ba70b6a5580338c02]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part52Safe : Family 0 11 even13Part52 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part53 : List Profile := [
  ⟨7538407, #[0x3982a38522ea2293c4600c02, 0xa38524d8860da4311a4e10c02, 0x80127]⟩,
  ⟨7538535, #[0x36a5084e2e95738a0300802, 0x86da92280ce20d95610c02, 0x800f3, 0x4d88661852808431183738c02, 0x18114b]⟩,
  ⟨7538542, #[0x8e3d9864d8ce808431183738c02]⟩,
  ⟨7539515, #[0x16e6c8f60284e80aca5580300ce2]⟩,
  ⟨7539607, #[0x206249c21184eb2baa00d0203c02]⟩,
  ⟨7539611, #[0x10e93be6038b340a0200c02, 0x1a204a02038022cce311c02, 0x801b3, 0x688122c802f9a0203bab40c02, 0x18116f]⟩,
  ⟨7539613, #[0x8e24a022caca03806ea82f40c02]⟩,
  ⟨7542375, #[0x136daa42238f740c0210836, 0x14a9084a48ce210c460dc02, 0x8014f, 0x5394a219229084300c4738836, 0x1811af]⟩,
  ⟨7543351, #[0x79a2af9846b0a6b008e200d02, 0xe2a8a4eb284600a6b40c02, 0x102028261ba6ab0c02b2d02, 0x1009e7, 0x180093]⟩,
  ⟨7543355, #[0x1e65390242aca28a4f00a6a00d02]⟩,
  ⟨7545271, #[0x86b980a8290622b6b00a1338802]⟩,
  ⟨7545307, #[0x2e611912318f28281a63802dad02]⟩,
  ⟨7546215, #[0x3e2da95652923388ae8c802, 0x15700b6a52ce24884a2b802, 0x80087, 0x518f2da9568992202c0200ce2, 0x181287]⟩,
  ⟨7546219, #[0x1464db6b009573884a02802, 0x14613b6a129570080b38802, 0x80287, 0xa19225594b00b6a12803388ae, 0x181143]⟩,
  ⟨7546221, #[0x52b6b388ae55c0201836, 0xa1b6a8c9573880663826, 0x80087, 0xae0694af88068c9560da8e, 0x1813e7, 0xa18c684b6a3286263a3209ce2, 0x282143]⟩,
  ⟨7546222, #[0x524d88652a26da8ae5582300ce2]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part53Safe : Family 0 11 even13Part53 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part54 : List Profile := [
  ⟨7547063, #[0x2e6f9c0209ce28a95622842, 0x868a84738be6d195622802, 0x80017, 0x2ca2182ef895622ce244842, 0x1e08a24956449d2, 0x688a2580e449d2, 0x282447, 0x962480f3888a10912, 0x383047, 0x11be674912068025588a, 0x484027, 0x501817, 0x58110f]⟩,
  ⟨7547195, #[0x39be681c025584e8a80b38802, 0x6caca13a0611ce244802, 0x13a0ab28a28191200ce2, 0x1008e7, 0xe682a060284eb280338912, 0x20190f, 0x280017]⟩,
  ⟨7547287, #[0xb9be244846b288a06d0203802, 0x70892b284684c021380e00ce2, 0x8010f]⟩,
  ⟨7547291, #[0x2e641a0a0ba070081a28aca01d02]⟩,
  ⟨7547293, #[0x10e41be68180f0081a2c83a01d02]⟩,
  ⟨7547315, #[0xb996af891202c46818e338802, 0x346f99569bce28a8e22c802, 0x4026ca068ac463884738802, 0x10096b, 0x1801a3]⟩,
  ⟨7547321, #[0x4380ef89122cc460ea0738806, 0x58e682a07119122cce20e806, 0x801a3]⟩,
  ⟨7548203, #[0x5298aca4d8f28cce20080a, 0x26205aca13a323cce202802, 0x80287, 0x518ca8a84e3cc0338c460080a, 0x1811b3]⟩,
  ⟨7550055, #[0x89a6a25c02c08433882655922, 0x402f98862bae248ce200956, 0x40212be62b94a48ce200956, 0x100a27, 0x1801af]⟩,
  ⟨7550059, #[0xdac02b8ce2489562b802, 0xb8b4648be7388ae55802, 0x800d3, 0xd248856f9ae22bce255802, 0x1810cf, 0x3e6d1922c0ce2128ae55802, 0x40250be65284a2bce255802, 0x3028cf, 0x382227]⟩,
  ⟨7550061, #[0x53a6adaae300ce21892209956, 0xceb8be64886338826d1956, 0x3e6488aec086f38b4609956, 0x100a27, 0x1800d3]⟩,
  ⟨7550062, #[0xcef9c0220ae24882338956, 0xb8be62bb4648ce209956, 0x488ae08be615ae255ce2, 0x1008cf, 0x1800d3, 0x36b0094e2b94a50ce208956, 0x4af9c022b922c082338956, 0x3028c7, 0x382227]⟩,
  ⟨7551031, #[0x10e44be69b81ac0aa2118e200d02]⟩,
  ⟨7551035, #[0x10e44a6ef9b0206902a88a340802]⟩,
  ⟨7553851, #[0x518f7118d62ea4a0485a00aae, 0x146118d63da4b40b6aab802, 0x3863da4a048d602d0200aae, 0x100903, 0x18016f]⟩,
  ⟨7553907, #[0x32642d0278c02dabaa11802, 0x32692c468084604aaf38802, 0x80127, 0x157388f600b6b00846, 0x18700baa12d0200846, 0x201b87, 0x4e292aaeda84a11802, 0x1573884612c02da802, 0x38310b, 0x402947, 0x14711be20484a11802abce2, 0x504927, 0x5810f3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part54Safe : Family 0 11 even13Part54 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part55 : List Profile := [
  ⟨7554411, #[0x14738b86558361ec021280a, 0x14655b6a3c8d61e83602c02, 0x80327, 0xe1a8e5184e55baa1280202c02, 0x181123]⟩,
  ⟨7554859, #[0x33b863284e3dd023580b00802, 0x808ce328f73884f1180a00c02, 0x80327]⟩,
  ⟨7554915, #[0x14a909ae1385212c462ece300802]⟩,
  ⟨7554922, #[0x14a90922398d6da8ba0dd021ec02]⟩,
  ⟨7557687, #[0xe2abb6a0ca4e1b84692d02, 0x10a4080a0c86f00b6a93d02, 0x801e7, 0xc980ada9020caae4286ec2d02, 0x1813e3]⟩,
  ⟨7557691, #[0x7980635856da8a25ba4a0cd02, 0x1253c46ab96e168f60090a, 0x6358a2abb6a5b8334090a, 0x1008bb, 0x1803e3]⟩,
  ⟨7557735, #[0xc9b6a1283292aaec292340842, 0xe1942128369ac029384204d02, 0x80187]⟩,
  ⟨7557747, #[0x10a9ab6a12a4e00c0211d02, 0x10a3dc02938461b8120cd02, 0x80387, 0xe190a11a6b0084a04a4e00d02, 0x181187]⟩,
  ⟨7557750, #[0x18642c024083340a4e10b6a, 0x32611856da86e49d02c2836, 0x803e3, 0x61a6a12b6b00a4e0d90340842, 0x181087]⟩,
  ⟨7561531, #[0xc9946558a2dac02138d616802, 0xcac8946f8d02138d60080a, 0xca39ae602b6a00d0235be2, 0x1008f3, 0x180347]⟩,
  ⟨7561563, #[0x326b984b008ca31b6a2b81b40802]⟩,
  ⟨7561579, #[0xb9a0ac8c470092200ce21280a, 0xc98ca138d700b6b408e60080a, 0x80147]⟩,
  ⟨7561587, #[0xb9a0ac8c47009021280b38802, 0xc995650c0213b6a12ce202802, 0x80147]⟩,
  ⟨7561690, #[0x2e641b26738a26083b3898e19c46]⟩,
  ⟨7562347, #[0xa195300b273880a5084a55802, 0x36ac9ce30084a5580a50802, 0x386c8c033884a2b92255802, 0x1008c7, 0x180343]⟩,
  ⟨7562539, #[0x548cb00d02898e60080a, 0x32ce200a26f8c463980a, 0x80347, 0x14689ce20ac023cc460180a, 0x181327, 0xc9b6b408e6328d70084e02802, 0x282343]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part55Safe : Family 0 11 even13Part55 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part56 : List Profile := [
  ⟨7562571, #[0x137008ca1281b1185a008ae, 0x4e3cc023285b1181a008ae, 0x80287, 0xc884e1285b008cb1181a008ae, 0x181343]⟩,
  ⟨7562595, #[0x51a86829230084b11ce202802, 0x51b2282c464884b0080b38802, 0x80343]⟩,
  ⟨7562601, #[0xd0a0b11c02898f33882a0180a, 0xc98cada8d700d02398060d80a, 0x80147]⟩,
  ⟨7562602, #[0x1008d682837408662a8e6, 0x8a4022a83738c4639866, 0x80327, 0x326328e7118aa1983700ce2, 0x181053, 0xc98ce3284b118aa1983700ce2, 0x282343]⟩,
  ⟨7565367, #[0x9b80ada9122180255ae240ce2, 0xd0a6e0294eb888600ce240956, 0x80347]⟩,
  ⟨7565371, #[0x26a538d2abb6ab881a40d0228802]⟩,
  ⟨7565403, #[0x4a31ae206b6a11aaf40802, 0xc612ae263b6a0684740802, 0x80403, 0xc6b8b6a12be206d0200846, 0x81a6b, 0x201347]⟩,
  ⟨7565415, #[0x26a539f2daaaeb881a0984340922]⟩,
  ⟨7565419, #[0x26af8aaedaae20684a0292340802]⟩,
  ⟨7565421, #[0x26a538d2daae206aae1882648d02]⟩,
  ⟨7565422, #[0x26ae18d235aae21b020d84248d02]⟩,
  ⟨7565427, #[0x26a539f2abb6ab881a11d0238802]⟩,
  ⟨7565430, #[0x3465494e7c886c08364084255ce2]⟩,
  ⟨7570103, #[0xf990a41baa55c0222802, 0x9390622ba24295700802, 0x8036b, 0x42956da916ea90600c02, 0xe8a4e429165590700802, 0x201be7, 0x2810e3, 0x23be603baa2683a0286a45c02, 0x3830b3]⟩,
  ⟨7570151, #[0x74baa0e89a1094222c02, 0x649d2e88030089a5088a, 0x803e7, 0x36a7480aea94222c0226802, 0x181187, 0x1d26088eda88a26baa10c02, 0xb260ba22388a00ce30089a, 0x302be7, 0x38200f]⟩,
  ⟨7570357, #[0xf24288a41be6029573887a0ec02]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part56Safe : Family 0 11 even13Part56 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part57 : List Profile := [
  ⟨7570893, #[0x3ba311ce21882b00982, 0x3c992e882a6086340c02, 0x8036b, 0xcf1180ee89c33882b00862, 0x1811c7, 0x3e61e8ce26ce20a8830088a, 0xcef99c2ea82a22d0220c02, 0x3029eb, 0x38212f]⟩,
  ⟨7571143, #[0xda986938b2228f65880340c02, 0x7ab6aea9622284a2ed0200c02, 0x801c7]⟩,
  ⟨7571639, #[0x3e6058b28a90e2195622ce200b2a]⟩,
  ⟨7572023, #[0xe880a93a2b00aee3895645802, 0x8e02baa0495642c0245802, 0xa93a2a3895600aee45c02, 0x100887, 0x180093]⟩,
  ⟨7572119, #[0xbab290a4190e93d03008022280e]⟩,
  ⟨7572373, #[0xb289a2e92f00ce20b80e, 0x1118ba0482f0086b3880e, 0x8010b, 0x10e4bc462983b3886a03c02, 0x1813a3, 0x249c22287b118a60ece30080e, 0x282207]⟩,
  ⟨7573127, #[0x3e6599ae2cbaa229eb4080f00802]⟩,
  ⟨7574071, #[0x13009e62690a11a4e45826, 0xba79c024086ebba4e45826, 0x8006b, 0x2462680b00ce2bb9029a802, 0x1e69389a118e245c0200aee, 0x201887, 0x2813a3]⟩,
  ⟨7575607, #[0x1f28a892bba6a55846ca8e200ce2]⟩,
  ⟨7575611, #[0xd2f9a2a9aac240956158a338802]⟩,
  ⟨7576087, #[0xf0aee159e604a4e1189a00916, 0x24e79aef008f6119160089a, 0x1e6bba4e048563dd0211802, 0x100b07, 0x1803a3]⟩,
  ⟨7576103, #[0x14f00aa31188e048869a80b38802]⟩,
  ⟨7576115, #[0x3c279a2abba6a15a4e118e340802]⟩,
  ⟨7576117, #[0x3c28aaa2c2c4602b2a4086a09916]⟩,
  ⟨7576118, #[0x3a242a2a79c0311a4e118e208916]⟩,
  ⟨7577783, #[0x8a4180e06bc2cad020283a, 0x26ee890603b2ada80a00ce2, 0x80447, 0x7490202956f0b2a06802, 0x7490602956f083aca81a, 0x2018e3, 0x11603902b98420689af083a, 0x302b47, 0x3812ef]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part57Safe : Family 0 11 even13Part57 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part58 : List Profile := [
  ⟨7577819, #[0x2e6128ae64bc258b6aca8c740802]⟩,
  ⟨7577831, #[0x6489612ba263b2a10d020e922, 0x4a1cbaa02bc2ca9220ed02, 0x4a609921083a48d02f0b2a, 0x100ae7, 0x1802ef]⟩,
  ⟨7577837, #[0x2189664ba26392218b2b4083a, 0xb9886f0ce2ca8060e89a, 0xb98c650bc2ca8720ed02, 0x100993, 0xe60baa48862f0b2b4083a, 0x2018b3, 0x2802ef]⟩,
  ⟨7577965, #[0x2e682942848c61898e8cb6a09ce2]⟩,
  ⟨7578013, #[0xe8896328c300a124581a1883a, 0x838c27091684a0b008620683a, 0x802e7]⟩,
  ⟨7578029, #[0x2e621a0a02a128cb6a9b8073882a]⟩,
  ⟨7578037, #[0x21a0a25a1222c0229ce21e83a, 0x1c2559164b8a6f0b2a0683a, 0x20e41a0a228f202c033883a, 0x100887, 0x1802e7]⟩,
  ⟨7578041, #[0x32ba23c91311a6e02ce20183a, 0x39462cbe670a1300ce20183a, 0x802e7]⟩,
  ⟨7578061, #[0x82896eaa3201962638834083a, 0x3e626962228f3008633883a, 0xe229c21881acabc34083a, 0x100a0f, 0x1802e7]⟩,
  ⟨7578073, #[0x328f2f981b009c22b8074083a, 0x39622bbe670ce2848070083a, 0x802e7]⟩,
  ⟨7578957, #[0x3a2839927aa32018cf4098e2082a]⟩,
  ⟨7581751, #[0x346da94e9bae22180a55ce240802]⟩,
  ⟨7581755, #[0xda8d253856b8902558a338802, 0x9aaa6538d2b890228d0206802, 0x80347]⟩,
  ⟨7581787, #[0x34663ae2a9be6068c612d0211802]⟩,
  ⟨7581799, #[0x34653aa663896b881a1082740922]⟩,
  ⟨7581803, #[0x34872f9b2a06922128362bd02, 0x3e663b0ac080a5084a00d02, 0x3e66498eb88025080a12d02, 0x100aa7, 0x180347]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part58Safe : Family 0 11 even13Part58 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part59 : List Profile := [
  ⟨7581805, #[0x2e625aa65398eca81a1892340826]⟩,
  ⟨7581806, #[0x3a21bb0615896b89562b82648ce2]⟩,
  ⟨7581811, #[0x3466394edaae26494202d0238802]⟩,
  ⟨7581814, #[0x34653b06b8956258862b82240ce2]⟩,
  ⟨7582791, #[0x2ef00aa67a85206936128af40802]⟩,
  ⟨7582795, #[0xc0856f999231853408ae12802, 0xc1aee7a8564d99212803408ae, 0x80287]⟩,
  ⟨7582797, #[0x7abe663a321cd0206882, 0x688201a8b1198e, 0x128a298f40882, 0x63a8b40806, 0xe5029a806, 0x201a33, 0x281063, 0x300b0b, 0x1a25a6a1ca8a20d02, 0x4038d3, 0x4803a3, 0x1eb1193663a320d87338882, 0x585287, 0xa9be69a9ea8c81a0d80740882, 0x686307]⟩,
  ⟨7582798, #[0x30289be663852158c664d0208882]⟩,
  ⟨7613671, #[0x286038ae8c8964d80340c26, 0x2b80e48c26a1d020e876, 0x2ba83099221d8960ed02, 0x1009ef, 0x180167, 0x282d288622a330983ab3842, 0x9203923098aea1d020e876, 0x302967, 0x382183]⟩,
  ⟨7613677, #[0x8648aaa2b896a1a33098760ed02]⟩,
  ⟨7613895, #[0x5224a068c84e03c26258420ed02]⟩,
  ⟨7615911, #[0x53ae21488a1580e10c260ed02, 0x1cac084e25c261096a09d02, 0xe13c26158520ed02, 0x303098565a84f40842, 0x18107b, 0x9b0560ec261396b40842, 0x2821cb, 0x3009a3, 0x3801c3]⟩,
  ⟨7616695, #[0xd2aa20e91309ace38842, 0x9b0163883b38aa2b3842, 0x80107, 0x41c261088a15aa34083a, 0x389ca10c260e912a8d02, 0x201887, 0x281093, 0x2611aa2c088a44896b3ce2, 0x2119ca44b022581aa8d02, 0x403893, 0x4831f3]⟩,
  ⟨7625178, #[0x10672ac6199ce28c260ed02, 0x2c67387b09d020e8a2, 0x16873c261d83b408a2, 0x10090f, 0x13ac61e9cf098a34083a, 0x2018c7, 0x2801c3, 0x41a06139b27387a28c260ed02, 0x383183]⟩,
  ⟨7625271, #[0x10e24ac211826ab86f0981254d02]⟩,
  ⟨7625275, #[0xb094e04c2611aae3d80254d02, 0x34846b08f6008d61581254d02, 0x801e7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part59Safe : Family 0 11 even13Part59 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part60 : List Profile := [
  ⟨7625334, #[0x14243ac2538264caae10c2654d02]⟩,
  ⟨7625430, #[0xb09ce1288b098ba08d02, 0x2e88a3dd0292822, 0x2ed029284a22822, 0x10098b, 0x24a128ba73d0222822, 0x201a47, 0x28008f, 0x928222ed024c84a, 0x14084a228ba08a4a, 0x403a67, 0x18488f, 0x9288a0ed022e84a, 0x8a4b4088a2e84a, 0x605877, 0x2e84a9282222d02, 0x168088ba12d02, 0xbb408221288a, 0x807933, 0x8871f3, 0x90688f, 0x98510f, 0xa03187, 0x8a1283a158bb40c26, 0x1ce128222e88b40c26, 0xb8b077, 0x429ce12c262e82222d02, 0xc8c2c3, 0x28c963, 0xd8d08f, 0xe0a983]⟩,
  ⟨7625626, #[0x1ca928c2738d61d8ba0ed02, 0x728c2928d61d8ba0ed02, 0x12a35a4a288760ed02, 0x4ac26288760ed02, 0xda04e288760ad02, 0x2018d3, 0x2811c3, 0x30090f, 0x3801e7, 0x42a06418c27387a2ec260ed02, 0x4841a3]⟩,
  ⟨7629651, #[0x34281c2612846abd0213802, 0x1a709b223d84e11aaf40802, 0x801b3, 0x81c26118f740aae13802, 0x10984e11b2340802, 0x3e3221184f09802, 0x28234b, 0x4261184ec8aaf40802, 0x38320b, 0x40190f, 0x1a7098f613b221180340aae, 0x5049b3, 0x5811e3]⟩,
  ⟨7631574, #[0xaa88ab8846258f70991340822, 0xd088e429ce2e88a12c2608d02, 0x80183]⟩,
  ⟨7638727, #[0x18662962228f6f1a8a2e802bbd02]⟩,
  ⟨7644085, #[0x146409c2038baf1b2a8387a0ed02]⟩,
  ⟨7644871, #[0x24259926068bad9a8a3daee00d02]⟩,
  ⟨7645367, #[0x116aa81ab3b66448e2bb842, 0x6aaa44ace2283a10aee, 0xf183a44aceaa8e210aee, 0x100887, 0x18002f, 0x2190622aaa10ce20eacecaaee, 0x282017]⟩,
  ⟨7645415, #[0x1a12aaad99ee2b80248d02caaee]⟩,
  ⟨7646299, #[0x1924d8ce05aee28d02a2802, 0xc60684ad9802a2846bbd02, 0x8010f, 0x4398a4d816068a340a8abb802, 0x181263]⟩,
  ⟨7646407, #[0x2821484a06b664d8962ba8b40802]⟩,
  ⟨7646661, #[0x282588eaf1936258ae1ea8b4083a]⟩,
  ⟨7653943, #[0xe0a662184604aee00ce226aae, 0x99816218ba0081338aeeab89a, 0x8010f]⟩,
  ⟨7653991, #[0xe098a6abc609922ab95340842, 0x50a66f181212aae2e802bbd02, 0x801ef]⟩,
  ⟨7654003, #[0x6ca6604bc611aeeab84b40802, 0x6194204bc62eb2a00aee12d02, 0x8010f]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part60Safe : Family 0 11 even13Part60 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part61 : List Profile := [
  ⟨7654006, #[0x10e50ac63898a0cbc6ab84340aee]⟩,
  ⟨7654102, #[0x4388e73bc612d022e88a08aee, 0xd89622e84af19ce08d0222aee, 0x80183]⟩,
  ⟨7660246, #[0x2aac89821188a44bc63dd0208aee]⟩,
  ⟨7660401, #[0xc8902f187a0291283d02, 0x1e912c880b40a0e, 0x1e9022ed0244a0e, 0x100927, 0x1e2408ba0c87acaa0e, 0x201917, 0x28018f, 0x16af18e20c80aca87a83d02, 0x38320b, 0x8294238bc61eb220291283d02, 0x484147]⟩,
  ⟨7661623, #[0x266d282ed081606aae268e2bb842]⟩,
  ⟨7661627, #[0x26643aaad981a40d02448a200aee]⟩,
  ⟨7661659, #[0x2aa9990ed9912068c34084600aee]⟩,
  ⟨7661671, #[0x266aab42f1a322180b40802bb922]⟩,
  ⟨7661675, #[0x266e0b6606aae4880a12d0200aee]⟩,
  ⟨7661677, #[0xaa81a7bb66ca92218d0209aee, 0x358922bb4205aae0182740aee, 0x80267]⟩,
  ⟨7661678, #[0x629ee24bc6cad024888208aee, 0x359ee24b6620922abd0208aee, 0x80267]⟩,
  ⟨7661683, #[0x266aa90ed981a11913408e200aee]⟩,
  ⟨7661686, #[0x266aab420b94244d02f18e210aee]⟩,
  ⟨7661750, #[0x266d2b420b9027388626bc6bb842]⟩,
  ⟨7661782, #[0x2c6d09827384b40bc61188a08aee]⟩,
  ⟨7661798, #[0x266aab4260a3209bc74092210aee]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part61Safe : Family 0 11 even13Part61 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part62 : List Profile := [
  ⟨7734199, #[0x1461d8461380e70baaf983b08d02]⟩,
  ⟨7735015, #[0x126129ae23a42f9baa0d84308d02]⟩,
  ⟨7735095, #[0xf26b84613baaf99e290d0200c22]⟩,
  ⟨7735099, #[0xea8f242a422ec4678a8f08802, 0x338f213baa2e9e340a4308802, 0x80103]⟩,
  ⟨7735143, #[0x3c9e2ea94290c46a384308836, 0x23baa0484af9d020da4308842, 0x80127]⟩,
  ⟨7735150, #[0x1223c98633baa80842f983740c22]⟩,
  ⟨7735771, #[0x2ce01be628837089a73898a, 0x212019a60d98a28be708ce2, 0x8010f, 0xb38023298a2884e81c2338be6, 0x181163]⟩,
  ⟨7736123, #[0x4390a32a12808ba0081310ce2, 0x2ce3c8ca13c422ece200a02, 0xa23284e84be708a0200ce2, 0x10090f, 0x1800e7]⟩,
  ⟨7736179, #[0xf65184e618168498a2ec4200ce2]⟩,
  ⟨7736215, #[0x2061aace708162e84f1083a03ce2]⟩,
  ⟨7736219, #[0x10e1a8168480e8084e2e83b10ce2]⟩,
  ⟨7736221, #[0x20605ace019c2038ba42c420ece2]⟩,
  ⟨7736551, #[0x52628920394a0dc2622c4340842]⟩,
  ⟨7736557, #[0x7b936598830983698d0310876, 0x3a8ce4d8160da6338c42b3862, 0x80183]⟩,
  ⟨7736635, #[0x111baa4da06a3c22a0802, 0xeabe613c22a3a6228802, 0x800e7, 0x3aa6c84f11a8e28c2298802, 0x18114b, 0x2126ca8f088a200a82, 0x212288cf10ce200a82, 0x302817, 0x146f9d03088a2a0802, 0x5a426f9a8e28802, 0xf9c222894740802, 0x5048cf, 0x5840cb, 0x603a07, 0x2064d8cf1180aa0ce308802, 0x706903, 0x782053]⟩,
  ⟨7736683, #[0xb38ce13be698ce21280b08802, 0x14a124dc2698a8f1080a0084a, 0x80143]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part62Safe : Family 0 11 even13Part62 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part63 : List Profile := [
  ⟨7736733, #[0x2066880e05ace4d9c61883b38c42]⟩,
  ⟨7736761, #[0x14a059b298ace288067183b38c42]⟩,
  ⟨7736775, #[0xb3a06708160383b3893710842, 0x6298205a120dce24dc4203842, 0x801a7]⟩,
  ⟨7736779, #[0x1ea0738be63183b0880e, 0x7bc473884a4d83b08a62, 0x801c7, 0x2ce139c269be60380338c22, 0x1810cf, 0x206f98c60ece203c22, 0x110c26a382a318f2, 0x1e805d0200be6, 0x3738c2231c46, 0x403937, 0x483077, 0x5028cb, 0x12a1200be708a6231ce2, 0x6059c7, 0x681053, 0x702163]⟩,
  ⟨7736781, #[0x18a60a0603816b39360dce218c42]⟩,
  ⟨7736782, #[0xce31ace98be60dce308882, 0xceb39c2f9a6208ce308882, 0x80067, 0x1e9c25da124d83a98ce310882, 0x181163]⟩,
  ⟨7736887, #[0x52218ba0494b09a8310d0200a22]⟩,
  ⟨7736891, #[0x4d85233c2628c4340a8288802, 0x408ce2894b10c26a080288d02, 0x8010f]⟩,
  ⟨7736935, #[0x1ee04886238ba88a8309c4340802]⟩,
  ⟨7736942, #[0xc63d8ce2e88e88a8309c4340822]⟩,
  ⟨7736947, #[0x526b94a388baa0a2309c4340802]⟩,
  ⟨7736950, #[0x2193252be6ea83688d0210c22, 0x438e2238bb09a8288d0310822, 0x80143]⟩,
  ⟨7736989, #[0xeac2340a22f980e0b876, 0xf9a8ea088308a220b876, 0x800a7, 0x3aaf98cf40c22038768882e, 0x18110b, 0x136428a6ea87690c234082e, 0x9220a22a087711c233882e, 0x3028f7, 0x382013]⟩,
  ⟨7737031, #[0x1aeea88f08d022280e0d842, 0x1822288e03c420dc2610d02, 0x801ef, 0x609c62380e228bb11c2338802, 0x18118b]⟩,
  ⟨7737038, #[0x3aa5883a2287708d0220a82, 0x6660a4223c420dc2740882, 0x801ef, 0x598c624a422087711c220dce2, 0x18118b]⟩,
  ⟨7737052, #[0xce4193643882908361dc2710d02]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part63Safe : Family 0 11 even13Part63 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part64 : List Profile := [
  ⟨7738935, #[0xba91c268894b108e340802, 0x136918428888f10c2740826, 0x80053, 0x294e3888e42c4309a4200d02, 0x1811af]⟩,
  ⟨7738939, #[0x13691852888a25290b10c2740802]⟩,
  ⟨7738998, #[0x539323d94a90c43098420dd02, 0x26a12c26918431088f40836, 0x3e6c293223a4210c2340836, 0x100927, 0x180143]⟩,
  ⟨7739175, #[0xf6158bb40c269188e0084e, 0x862ec4290d022380213c26, 0x8026b, 0x6b94e9085210c430984e09d02, 0x18114b]⟩,
  ⟨7739179, #[0x52a461bc262ec423984f4082a, 0x33a421b8bb0884e3cc473882a, 0x8026b]⟩,
  ⟨7739181, #[0x9193738a1251c221882a, 0x4a427408631082a, 0x188cec2c231182a, 0x100a8f, 0x1251a1309c420a862, 0x201a6b, 0x28014f, 0x14e2181290d0218c420ac26, 0x3830f7, 0xcef9b0a9088201d030882a, 0x2463d80b0994601c434082a, 0x5049e3, 0x58414b]⟩,
  ⟨7739182, #[0x78a465188e2ec4309d020884e, 0x528ce8088232c231182213ce2, 0x800f7]⟩,
  ⟨7739190, #[0x6b94e52a421184f10c2740822, 0x30af98f21184f40a4208c22, 0x1ea033884708a4711826, 0x1ba4211ce213c2209c46, 0x181137, 0x20094b, 0x280087]⟩,
  ⟨7739194, #[0x33a42528ba1b84f10c260ad02, 0xf9ce2848a290c221386e, 0x52c2628d0310a421e84e, 0x1009e3, 0xba9084e3cc470886f3882a, 0x201853, 0x2800e7]⟩,
  ⟨7739959, #[0x86798469a94f09ac31080204d02]⟩,
  ⟨7739963, #[0x5390310c269a8a2b0a4740802, 0x10291c262894f10802b0d02, 0x1020bc269186e28c42b0d02, 0x1009b3, 0x18010f]⟩,
  ⟨7740022, #[0x5398609a6a4cc4309ac210d02, 0x5390309a4609a6ab0c4210d02, 0x80143]⟩,
  ⟨7740203, #[0x26a34a12a886e398bb108120ace2]⟩,
  ⟨7740218, #[0xf6518d2a8a122e86e4c82b10ce2]⟩,
  ⟨7740274, #[0x1b29a9f23886e84a460dc4211ce2]⟩,
  ⟨7740471, #[0x26a5294e6bc2611c4238a8340802]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part64Safe : Family 0 11 even13Part64 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part65 : List Profile := [
  ⟨7740475, #[0x26a5290253c2633c42a0d0228802]⟩,
  ⟨7740526, #[0x1ee2492262c2620ac31082298d02]⟩,
  ⟨7740534, #[0x522482e628e309ac310a6210d02]⟩,
  ⟨7740715, #[0x26a848ca3994f0984f1080aa3802]⟩,
  ⟨7740730, #[0x5251a124da820bc2628c42a386e]⟩,
  ⟨7741879, #[0x2590651c22eaa0a10d021383a, 0x4421d9c203d02ea8469b83a, 0x7603bab40a6e4480a1383a, 0x100903, 0x180087]⟩,
  ⟨7742695, #[0x1ae59be6ea94a0d88a03c2210d02]⟩,
  ⟨7742701, #[0xc633be62b96603c22ea8361dd02]⟩,
  ⟨7742775, #[0x3e6ea84e3c9ae5a80b40a6e44802]⟩,
  ⟨7742823, #[0x21baa63a128c84ea3a0a02802, 0x42282baa84a8e4884a2b802, 0x4421384a84a8e2bc265a802, 0x100a87, 0x180143]⟩,
  ⟨7742887, #[0x1c2518f2f9baa5a84f0883b40842]⟩,
  ⟨7742919, #[0x1e93658a8e25a120dc22038ae, 0x598973887a4d80f08a122b83a, 0x801c7]⟩,
  ⟨7743671, #[0xf9ce2b39120383a22842, 0xca01a03d024488a0e842, 0x80093, 0x3e603d0211baa229120e876, 0x181017, 0x5886ea80aaa88a0e9121dd02, 0x282097]⟩,
  ⟨7743707, #[0x1b2058c6ea98a03c422b83740876]⟩,
  ⟨7743719, #[0x63c42ea98a02d02038361d922, 0x2498f38c420398ab383648842, 0x80183]⟩,
  ⟨7743725, #[0x4433898a2b80eb39221d836, 0x639ee48a320383740876, 0xea80a48a3340aaa1d836, 0x100883, 0x180097, 0x21aab38c422b98a48ace1d836, 0x282183]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part65Safe : Family 0 11 even13Part65 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part66 : List Profile := [
  ⟨7743859, #[0x518f309c4340a0a6280a13802, 0xb398f108f28280b3884e62802, 0x80143]⟩,
  ⟨7743895, #[0x26eb3be7389121080e1383a, 0x111a6e44ce20383a1084e, 0x111a06039121083b3884e, 0x100817, 0x18010f, 0x81816f981b40912038421383a, 0x2821a3]⟩,
  ⟨7743923, #[0x41ace1da6f1080e02ce21383a, 0x6be69b80f4087a448461383a, 0x801a3]⟩,
  ⟨7743943, #[0x206249c2ea8171080f408420e84e]⟩,
  ⟨7743955, #[0x3aaf9983408760ec220384e, 0x1830998b10d020080e2b84e, 0x80207, 0x5a126290f1080e00ce22b84e, 0x181163]⟩,
  ⟨7744567, #[0x3e6a1c26529ae11a6238d0244802]⟩,
  ⟨7744571, #[0x2873881711a623391228802, 0x28640ce244c4633a6228802, 0x80137, 0x40c2206a62a394a28a2711802, 0x18110f]⟩,
  ⟨7744603, #[0x4e20590e33c4644a6228802, 0x10e30ce24484633a6311802, 0x80137, 0x44816a3a82068a311802, 0x18aa081a05c4628802, 0xf0989120684711802, 0x28218f, 0x301b4b, 0x4b088c633a8211ce200c46, 0x403937, 0x481287]⟩,
  ⟨7744615, #[0x422eac46a394a9892212802, 0x442a08ae12c274094a00922, 0x80287, 0xa198b098869894b1092340802, 0x181093]⟩,
  ⟨7744619, #[0x3aa48aaaa3c46528ae12802, 0x422a0923388ae12c4652802, 0x80287, 0x4881aa0c2252a8e128af11802, 0x1811b3]⟩,
  ⟨7744621, #[0x92a198b09a625292310d0209862]⟩,
  ⟨7744622, #[0x2868cc26a3a631192220822, 0x22614c22098cf38a6219c46, 0x80093, 0x2198a488af10a8252c2608d02, 0x1811ef]⟩,
  ⟨7744627, #[0x4e289c226bc46528ae38802, 0x28338c22529ae2bc46008e2, 0x802ab, 0x5098b08a822bce23894b11802, 0x181053]⟩,
  ⟨7744630, #[0x5244a8309a8f118ae38822, 0x28611c226b8e338a6311822, 0x80093, 0x5098a2b8e310a8252c2608d02, 0x18110f]⟩,
  ⟨7744679, #[0x3e6eaa826b81652a334088a09842]⟩,
  ⟨7744685, #[0x422a0bab1188a598821d83a, 0x442a088b09883409661d83a, 0x801ef, 0x9b81a52a8220967108074083a, 0x181093]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part66Safe : Family 0 11 even13Part66 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part67 : List Profile := [
  ⟨7744711, #[0xa1967098964dd020383a2b876, 0x7185260c260e88b1080f40876, 0x80093]⟩,
  ⟨7744715, #[0xa1a3205ce20383b118c62b876, 0xa19630883b388c6038af11876, 0x801b3]⟩,
  ⟨7744717, #[0x71a62eac4231d02058820e876, 0x60baaa088a058820ec4340876, 0x80093]⟩,
  ⟨7744718, #[0xa196698c43098c74083a1d882, 0x7b96222a820ec271087740882, 0x80093]⟩,
  ⟨7744739, #[0x3648cce3119225280e2b802, 0x18b0880e0dce248c4602876, 0x80287, 0xa19830883a48ce2038af11876, 0x1811b3]⟩,
  ⟨7744741, #[0x92629eea0c2648c422b82740876]⟩,
  ⟨7744742, #[0xa198a98c43098aa48d0209876, 0x34a0ea32a0c2621c4622842, 0x1af09d0248a822bc4209876, 0x100967, 0x180183]⟩,
  ⟨7744745, #[0x719ef089233880f1183a2b876, 0x6ca8f08baa4880e0dc462b876, 0x80183]⟩,
  ⟨7744748, #[0xa198a2aa6248c4309d0209876, 0x24a8e48a83088aeea82711876, 0x80183]⟩,
  ⟨7744791, #[0x20a439a709c4613a8e119123c802]⟩,
  ⟨7744819, #[0x526ca06a0c2638c4602a8e44802]⟩,
  ⟨7744839, #[0x6c22848aea39362596a12802, 0x828ae06a3213817408963c802, 0x80287]⟩,
  ⟨7744867, #[0xa1a6284c2648a8f1084a02802, 0x6cacea092309a8f108f202802, 0x80147]⟩,
  ⟨7744903, #[0xb3a82059c31088b388f21083a, 0x829662581b40c22138f20e842, 0x801a7]⟩,
  ⟨7744931, #[0xb3a0659c2603a8f1084e02802, 0x6ca62b3c263c966a3c4213802, 0x801a3]⟩,
  ⟨7744963, #[0xa0ace708163cce24dc422b802, 0x18a6096b40c264dc423c802, 0x18a5a9833884f088f311802, 0x100a87, 0x1801a7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part67Safe : Family 0 11 even13Part67 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part68 : List Profile := [
  ⟨7744965, #[0x18a589ee03c264d8af10d021d836]⟩,
  ⟨7744966, #[0xb3a62709764dc43388f20e842, 0x1831196b389370883a3c842, 0x1825ac420e84f40c263c842, 0x100a87, 0x1801a7]⟩,
  ⟨7746615, #[0xc29af10a6eaa8e2b884740802, 0x5689ce2c0a6e3884600c46, 0x1a89846c0a6a38c4200d02, 0x1009f3, 0x18014f]⟩,
  ⟨7746619, #[0xc2a8e40a6e15aaab8c4628802, 0x112339029bae3388a200c46, 0x14aa190233a6f108a200d02, 0x100b0b, 0x18014f]⟩,
  ⟨7746670, #[0x9a8cf10c2648ae220aaa08d02, 0x28621c22088af38b0248c46, 0x226219222b822c0b0b10d02, 0x1008d3, 0x18014f]⟩,
  ⟨7746678, #[0x149af10c262bae2aa8e340822, 0x526b8af09ae3108e208d02, 0x1f2128af10902c2b0208d02, 0x100a27, 0x18014f]⟩,
  ⟨7746855, #[0x14a53b0a6bc429b84f408425a826]⟩,
  ⟨7746870, #[0xb89128294638a8f09c4611822, 0x9a91213897099ae5a84340826, 0x8014b]⟩,
  ⟨7747639, #[0x53c2710a6b408e2a8846c0802, 0xf980a069129a80340aa240b02, 0x801f3]⟩,
  ⟨7747643, #[0xd253a6a06c4240aa3408a2c0802]⟩,
  ⟨7747694, #[0x14e3488710b0a2b922a8822c0d02]⟩,
  ⟨7747702, #[0x14e639431082ec2aa238b0210d02]⟩,
  ⟨7747954, #[0x26a6cc22c0aa23886e11c473882e]⟩,
  ⟨7750459, #[0xeac422ea12329e242802, 0xe18d68490aab80a04802, 0x80103, 0x24a51baa16812008baaba12, 0x181153, 0x51c42eab26289e2928cb40802, 0x2820c3]⟩,
  ⟨7750515, #[0x152c9baa9284aabd0200846, 0xe190aeaaae849e211802, 0xeab8740a4aab84a11802, 0x1008e7, 0x180147, 0x428f6c9a030981200846abd02, 0x282127]⟩,
  ⟨7754295, #[0x8602aae5494e92b0a2380204d02]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part68Safe : Family 0 11 even13Part68 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part69 : List Profile := [
  ⟨7754299, #[0x15952358f6c9a4a00a4611d02, 0x44235a4640b263d80242d02, 0x63da4611c420c8d642d02, 0x1008bb, 0x1800d3]⟩,
  ⟨7754358, #[0x8649c22539520d88ec2a4610d02]⟩,
  ⟨7754539, #[0x146798d71087a928f22e8134082a]⟩,
  ⟨7754554, #[0x146359e63cc42928ba1e9320ad02]⟩,
  ⟨7754610, #[0x146788e2c9c421ec269183740846]⟩,
  ⟨7758195, #[0xc9c42d096b40c261384a02802, 0xd2aae50c2612b431184e02802, 0x80147]⟩,
  ⟨7761975, #[0x15253c26ab80a21b42b8d0200902]⟩,
  ⟨7761979, #[0x14e548d2ab81ad0ae240d0228802]⟩,
  ⟨7762030, #[0x2583309aae21b42b884340922, 0x6389621b0a10aae0d922c0d02, 0x8014f]⟩,
  ⟨7762038, #[0xc9aae2588709d0240b420d842, 0x538867caae0db02c290210d02, 0x80153]⟩,
  ⟨7762290, #[0xc9aaed0c271185a1b8e20d846, 0x82856c08e3389f31187a11836, 0x80147]⟩,
  ⟨7766711, #[0x23c22f9812269164280aea802, 0xf988f0890aea80e0e89a02916, 0x800e3]⟩,
  ⟨7766759, #[0x2ee1dc2261baa2e83a26942, 0x32ad9baa1c8362e89a5088a, 0x80127, 0xf9b2a50b661283622842ead02, 0x18100f]⟩,
  ⟨7766965, #[0x1462392e7080f11c221e8bb3883a]⟩,
  ⟨7767453, #[0x447089c64dbaa459a20e862, 0x7708a0f4083a22baa688a6, 0x80107, 0x3e64589b08baa0e9a21880e, 0x8388b08d02ea8ca189a2, 0x20f0880e4587a0a9a2, 0x268f182b1180e1e9a2, 0x302a8f, 0x3820c3, 0x401907, 0x4810f3]⟩,
  ⟨7767501, #[0x1088cef989aea82a2088a, 0xceeac222683622882, 0x422ea9620dd0222882, 0x100967, 0x18020f, 0x1920dbe65887b40c2222882, 0x282077, 0x719926082a22be61ed0308882, 0x3831eb]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part69Safe : Family 0 11 even13Part69 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part70 : List Profile := [
  ⟨7767751, #[0x3e6f19aea288a0dd023d842, 0x3e664c223d8425888a0dd02, 0x80167, 0x3e6a2bc622837409823d842, 0x4427a962f188a0dd023d842, 0x201967, 0x281187]⟩,
  ⟨7768247, #[0xbb2ad9aef3880e2689222842, 0xb388a4180e10aee0e892cace2, 0x80017]⟩,
  ⟨7768295, #[0x8605992629eef9836ca8434088a]⟩,
  ⟨7768631, #[0x5be602baaca90a2681245802, 0x3aad9aee2eb2a268e245802, 0xe8bb812cace226802, 0x2ee0280226ce204b2a, 0x181047, 0x23baaf981245802, 0x89012f9b2a00ce2, 0x3028f7, 0xbacaaee04baa00916, 0x40380b, 0x4822cf, 0x500817, 0x580087]⟩,
  ⟨7768679, #[0xf18861c813408ba0db2a, 0x4a2483610b2b38812, 0x2eb2a3daee04872, 0x2e32a2483604872, 0x181027, 0x200bc7, 0x280447, 0x4af9ace50836ca84338812, 0x383017, 0x3e662bc64988610836cad02, 0x3e6618862681210836cace2, 0x504817, 0x5841ef]⟩,
  ⟨7768691, #[0x10e0590a04993118ba12802ca916]⟩,
  ⟨7768694, #[0x865d90e4cbe66489a0d842ca916]⟩,
  ⟨7768727, #[0xf9b66ca90b3889a1082e2280e, 0x3e61190aca89a0482f3880e, 0x76428ba0b90604c4203ce2, 0x100acf, 0x180017]⟩,
  ⟨7768775, #[0xf998aeab2a03d02588420d88a, 0xd9be67bb2a5884a0d88b38842, 0x80187]⟩,
  ⟨7768787, #[0x442b3906038121d8362e916, 0x111c221d8362e92612916, 0x64837119261291611b2a, 0x100b67, 0x18010f, 0xf1aee41ace03b2a008ba04916, 0x282183]⟩,
  ⟨7768790, #[0x10e1a9764cc4664836ca84a2e916]⟩,
  ⟨7768945, #[0x3da06f1c4262903408361c8ba, 0x519023c98b10bc60d8ba1cd02, 0x8010f]⟩,
  ⟨7768981, #[0x2064389a0586b1092e2ece20e80e]⟩,
  ⟨7769179, #[0xc6eaaee05a62629b340a8a008a2]⟩,
  ⟨7769287, #[0xf1be67b962a280e0dd0222842, 0x14c46249ea12c220dce222842, 0x8018b]⟩,
  ⟨7769373, #[0x163cc4233a8226ce20b862, 0x366438f310a82248620ace2, 0x802cf, 0x1624a8230c433889a1882e, 0x12ed9a622487b38c420b882, 0x201acf, 0x281207]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part70Safe : Family 0 11 even13Part70 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part71 : List Profile := [
  ⟨7769421, #[0x3661e89a31c43389a62082a, 0x3664d9ef109a63a8633882a, 0x80213, 0x3c61e98b408c669c422082a, 0x726998a7b937388831082a, 0x201a13, 0x281283]⟩,
  ⟨7769493, #[0x849c668c421e83b38936038a6, 0x36626ce3109361e82e038a6, 0x1a73889b109360e8a60387a, 0x1009a3, 0x180207]⟩,
  ⟨7769541, #[0x3c67ac421ed02039620d936, 0xf9d021e81622836, 0x3c4e31087a2283a, 0x100b67, 0x4422280e0ed027b816, 0x201993, 0xf99620388a1ec220dd02, 0x3029af, 0x380207, 0x849a67080e0587b38c420e936, 0x4841c7]⟩,
  ⟨7769623, #[0x110d0204bc62e9eaa0a223d802, 0x119167a89af1936a0802, 0xf9846a2a8226ce204802, 0x100b67, 0x3b0171089aa08433882e, 0x238424da820bc2226ce2, 0x2823e7, 0x3019af, 0x380053]⟩,
  ⟨7769671, #[0x3aa909ae49aee05a8a128bb40802]⟩,
  ⟨7769683, #[0x10e6ba42bbbc64dd02a284a11802]⟩,
  ⟨7769686, #[0x10e6ba42bbbc64dd0211a8a12822]⟩,
  ⟨7769735, #[0x6bc4671c22228ba7ace203802, 0x6b96622c23118ba7a80e00ce2, 0x80053]⟩,
  ⟨7769749, #[0x5ace71c4222ce22e80e1d82e, 0x2eeb3c233880e2286a2982e, 0x2ee26c22299361ace20382e, 0x100a23, 0x1801af]⟩,
  ⟨7769795, #[0xbb812f1a423d962a28bb40802, 0x58aee3d926f1a22a28bb40802, 0x80187]⟩,
  ⟨7769797, #[0x18a61962f188a3dc421d837408ba]⟩,
  ⟨7769798, #[0x18a6188e24bc6228f71083740842]⟩,
  ⟨7769809, #[0x61a22f18f7108364dd021d8a6, 0x6b80ef1c42458364dace29876, 0x80183]⟩,
  ⟨7769812, #[0x18a6196222836f187710d023d8ba]⟩,
  ⟨7774391, #[0x21a6e40aaa02aee2683aea876, 0x9b902448860eaaa1dbab4080a, 0x80443]⟩,
  ⟨7774427, #[0x16244aee2b8c7408760ebaa, 0x18e28b4a418c60ebab11876, 0x80423, 0x448c2aa98ebb876119820ed02, 0x181193]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part71Safe : Family 0 11 even13Part71 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part72 : List Profile := [
  ⟨7774439, #[0x110aaad984a1d836ead0202922, 0x760db4a2bb6626942, 0x7660aaad99220dd02, 0x100897, 0xaa8361287602b6740922, 0x201887, 0x10b66caaaa6083648d02, 0x21aaad980a0d922cad02, 0x38304b, 0x402c43, 0x48001b]⟩,
  ⟨7774445, #[0x9621aaa2bb668cbaa488760dd02]⟩,
  ⟨7774645, #[0x70a6eca81b40a0a4b8a61e83a, 0x4e3108868292e268a60e87a, 0x1060692e02c2282d020e87a, 0x100897, 0x1800f3]⟩,
  ⟨7775323, #[0xbb912aa98e289ea3385340802, 0x3c6aa84a2b9ea3385311802, 0xc2ea98e44aaa339ea11802, 0x100aef, 0x1804e3]⟩,
  ⟨7775431, #[0x36625a8a108361488a03d02, 0x3c660936038522b836a2d02, 0x803e7, 0x649af089ea4d84b40852008ae, 0x1811c7]⟩,
  ⟨7775435, #[0x1aaab66bba8a148c612803408ae]⟩,
  ⟨7775437, #[0xaab6710bab4088a1d83658882, 0x2aa22c22ea9ea5983740882, 0x724d9eaea963088820dd02, 0x1008cf, 0x180097]⟩,
  ⟨7775438, #[0x963388a64a8a0d85340882, 0xc663baaaa9620da8a20d02, 0x803e7, 0x19be660a8a639934083a14882, 0x1811c7]⟩,
  ⟨7775685, #[0x9708937408f20d9621e8ae, 0x964d80e0dc225887b408ae, 0x80193, 0x68970880e59d024d87a0e8ae, 0x1811c7]⟩,
  ⟨7782967, #[0x1164280a2381200baaab89a, 0xe245b62bbbc6028022389a, 0x80423, 0x3db66c99020290b38802ab89a, 0x181387]⟩,
  ⟨7783015, #[0xe18f649b2b38b66508420c89a, 0x61b82f19aa4884aca8420cd02, 0x802ef]⟩,
  ⟨7783027, #[0x3826195242bc604b2a11d020084a]⟩,
  ⟨7783030, #[0xe1bc6ca90ad8916119260889a, 0xe1aae3da4b389260c88e1089a, 0x80087]⟩,
  ⟨7783094, #[0x3db864cbc6119ce428222685a, 0xd888e22822f190a2e9ce1689a, 0x80153]⟩,
  ⟨7783126, #[0xe0b6710992428221184b4088a, 0xc9b6260c4211bc7408222284a, 0x80187]⟩,
  ⟨7783142, #[0x38649b6308ce20c9421089a, 0x126d887708943388322e89a, 0x802ef, 0xbbb263d83260c2248ce226842, 0x1810ef]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part72Safe : Family 0 11 even13Part72 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part73 : List Profile := [
  ⟨7783281, #[0x442d99e23c9020dd022e872, 0x3ab10b663c872408334080a, 0x80383, 0xeac423cb661c9422e83678d02, 0x181147]⟩,
  ⟨7790647, #[0x32645bc6abaeed080a2189a40802]⟩,
  ⟨7790651, #[0x791022881b40aee00b22, 0x1a4408a2ab802d0d02, 0x5a342ab8a206802, 0xabb420181a02832, 0x181103, 0x200ce3, 0x280443, 0x6a26e408a2d0aef40802, 0xd628b2311802, 0x1a8d98a311802, 0x4843ab, 0x35b223080a00c46, 0x585103, 0x8901a28b2311802, 0x308d600b231180a, 0x706903, 0x78626f, 0x803ce3, 0x883423, 0x9b902aa8a2d091340802, 0x1a840a6e28b4200d02, 0xa00c23, 0xa89b27, 0x5a342ab8a206802, 0xd09120680602832, 0xc0b903, 0x20cb27, 0xc29b80ac88d600aaa, 0x593429baaa28802, 0xd0aaa9b8c20080a, 0xe8e103, 0xf0dbab, 0xf8d423, 0x100b4e3, 0x1089387]⟩,
  ⟨7790683, #[0x32a63aee12b4231d0211802, 0x32663b421281b118c611802, 0x804e3, 0xc9aae63aeed084a31d0211802, 0x181193]⟩,
  ⟨7790695, #[0x96c999263a32d08860dd0210922]⟩,
  ⟨7790699, #[0xab952ea806c880a5083612d02, 0xabb8263b220180a5084a0dd02, 0x80387]⟩,
  ⟨7790701, #[0x19225b2663a32d0886189220dd02]⟩,
  ⟨7790702, #[0x3866498eca84ad08c61083740942]⟩,
  ⟨7790707, #[0xe0bc644b22bb9434080a38802, 0x3c6e0b225080a44d0238802, 0x32663912d080a508e200d02, 0x100993, 0x180153]⟩,
  ⟨7790710, #[0x152aab2af1b42168862683640842]⟩,
  ⟨7790774, #[0x3269b9ce0eaee16baa4089a21842]⟩,
  ⟨7790798, #[0x2aa8c8961dbc6d088b408820d962]⟩,
  ⟨7790806, #[0x2aacab6625bab4084a1096222836]⟩,
  ⟨7790810, #[0x2aacabc612b42168ae5886711836]⟩,
  ⟨7790812, #[0x2aaca8d663896d086620d0258836]⟩,
  ⟨7790822, #[0x152aab2ad984aea9820dd0210922]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part73Safe : Family 0 11 even13Part73 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Part74 : List Profile := [
  ⟨7790828, #[0x152c98ef088d6d08c61883650d02]⟩,
  ⟨7790961, #[0x64b86d99125087a38d020d80a, 0x64b2650b663887a44d020d80a, 0x80153]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Part74Safe : Family 0 11 even13Part74 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even13Group0 := even13Part00 ++ even13Part01
private theorem even13Group0Safe : Family 0 11 even13Group0 := appendFamilies even13Part00Safe even13Part01Safe

private def even13Group1 := even13Part02 ++ even13Part03
private theorem even13Group1Safe : Family 0 11 even13Group1 := appendFamilies even13Part02Safe even13Part03Safe

private def even13Group2 := even13Group0 ++ even13Group1
private theorem even13Group2Safe : Family 0 11 even13Group2 := appendFamilies even13Group0Safe even13Group1Safe

private def even13Group3 := even13Part04 ++ even13Part05
private theorem even13Group3Safe : Family 0 11 even13Group3 := appendFamilies even13Part04Safe even13Part05Safe

private def even13Group4 := even13Part07 ++ even13Part08
private theorem even13Group4Safe : Family 0 11 even13Group4 := appendFamilies even13Part07Safe even13Part08Safe

private def even13Group5 := even13Part06 ++ even13Group4
private theorem even13Group5Safe : Family 0 11 even13Group5 := appendFamilies even13Part06Safe even13Group4Safe

private def even13Group6 := even13Group3 ++ even13Group5
private theorem even13Group6Safe : Family 0 11 even13Group6 := appendFamilies even13Group3Safe even13Group5Safe

private def even13Group7 := even13Group2 ++ even13Group6
private theorem even13Group7Safe : Family 0 11 even13Group7 := appendFamilies even13Group2Safe even13Group6Safe

private def even13Group8 := even13Part09 ++ even13Part10
private theorem even13Group8Safe : Family 0 11 even13Group8 := appendFamilies even13Part09Safe even13Part10Safe

private def even13Group9 := even13Part11 ++ even13Part12
private theorem even13Group9Safe : Family 0 11 even13Group9 := appendFamilies even13Part11Safe even13Part12Safe

private def even13Group10 := even13Group8 ++ even13Group9
private theorem even13Group10Safe : Family 0 11 even13Group10 := appendFamilies even13Group8Safe even13Group9Safe

private def even13Group11 := even13Part13 ++ even13Part14
private theorem even13Group11Safe : Family 0 11 even13Group11 := appendFamilies even13Part13Safe even13Part14Safe

private def even13Group12 := even13Part16 ++ even13Part17
private theorem even13Group12Safe : Family 0 11 even13Group12 := appendFamilies even13Part16Safe even13Part17Safe

private def even13Group13 := even13Part15 ++ even13Group12
private theorem even13Group13Safe : Family 0 11 even13Group13 := appendFamilies even13Part15Safe even13Group12Safe

private def even13Group14 := even13Group11 ++ even13Group13
private theorem even13Group14Safe : Family 0 11 even13Group14 := appendFamilies even13Group11Safe even13Group13Safe

private def even13Group15 := even13Group10 ++ even13Group14
private theorem even13Group15Safe : Family 0 11 even13Group15 := appendFamilies even13Group10Safe even13Group14Safe

private def even13Group16 := even13Group7 ++ even13Group15
private theorem even13Group16Safe : Family 0 11 even13Group16 := appendFamilies even13Group7Safe even13Group15Safe

private def even13Group17 := even13Part18 ++ even13Part19
private theorem even13Group17Safe : Family 0 11 even13Group17 := appendFamilies even13Part18Safe even13Part19Safe

private def even13Group18 := even13Part20 ++ even13Part21
private theorem even13Group18Safe : Family 0 11 even13Group18 := appendFamilies even13Part20Safe even13Part21Safe

private def even13Group19 := even13Group17 ++ even13Group18
private theorem even13Group19Safe : Family 0 11 even13Group19 := appendFamilies even13Group17Safe even13Group18Safe

private def even13Group20 := even13Part22 ++ even13Part23
private theorem even13Group20Safe : Family 0 11 even13Group20 := appendFamilies even13Part22Safe even13Part23Safe

private def even13Group21 := even13Part25 ++ even13Part26
private theorem even13Group21Safe : Family 0 11 even13Group21 := appendFamilies even13Part25Safe even13Part26Safe

private def even13Group22 := even13Part24 ++ even13Group21
private theorem even13Group22Safe : Family 0 11 even13Group22 := appendFamilies even13Part24Safe even13Group21Safe

private def even13Group23 := even13Group20 ++ even13Group22
private theorem even13Group23Safe : Family 0 11 even13Group23 := appendFamilies even13Group20Safe even13Group22Safe

private def even13Group24 := even13Group19 ++ even13Group23
private theorem even13Group24Safe : Family 0 11 even13Group24 := appendFamilies even13Group19Safe even13Group23Safe

private def even13Group25 := even13Part27 ++ even13Part28
private theorem even13Group25Safe : Family 0 11 even13Group25 := appendFamilies even13Part27Safe even13Part28Safe

private def even13Group26 := even13Part30 ++ even13Part31
private theorem even13Group26Safe : Family 0 11 even13Group26 := appendFamilies even13Part30Safe even13Part31Safe

private def even13Group27 := even13Part29 ++ even13Group26
private theorem even13Group27Safe : Family 0 11 even13Group27 := appendFamilies even13Part29Safe even13Group26Safe

private def even13Group28 := even13Group25 ++ even13Group27
private theorem even13Group28Safe : Family 0 11 even13Group28 := appendFamilies even13Group25Safe even13Group27Safe

private def even13Group29 := even13Part32 ++ even13Part33
private theorem even13Group29Safe : Family 0 11 even13Group29 := appendFamilies even13Part32Safe even13Part33Safe

private def even13Group30 := even13Part35 ++ even13Part36
private theorem even13Group30Safe : Family 0 11 even13Group30 := appendFamilies even13Part35Safe even13Part36Safe

private def even13Group31 := even13Part34 ++ even13Group30
private theorem even13Group31Safe : Family 0 11 even13Group31 := appendFamilies even13Part34Safe even13Group30Safe

private def even13Group32 := even13Group29 ++ even13Group31
private theorem even13Group32Safe : Family 0 11 even13Group32 := appendFamilies even13Group29Safe even13Group31Safe

private def even13Group33 := even13Group28 ++ even13Group32
private theorem even13Group33Safe : Family 0 11 even13Group33 := appendFamilies even13Group28Safe even13Group32Safe

private def even13Group34 := even13Group24 ++ even13Group33
private theorem even13Group34Safe : Family 0 11 even13Group34 := appendFamilies even13Group24Safe even13Group33Safe

private def even13Group35 := even13Group16 ++ even13Group34
private theorem even13Group35Safe : Family 0 11 even13Group35 := appendFamilies even13Group16Safe even13Group34Safe

private def even13Group36 := even13Part37 ++ even13Part38
private theorem even13Group36Safe : Family 0 11 even13Group36 := appendFamilies even13Part37Safe even13Part38Safe

private def even13Group37 := even13Part39 ++ even13Part40
private theorem even13Group37Safe : Family 0 11 even13Group37 := appendFamilies even13Part39Safe even13Part40Safe

private def even13Group38 := even13Group36 ++ even13Group37
private theorem even13Group38Safe : Family 0 11 even13Group38 := appendFamilies even13Group36Safe even13Group37Safe

private def even13Group39 := even13Part41 ++ even13Part42
private theorem even13Group39Safe : Family 0 11 even13Group39 := appendFamilies even13Part41Safe even13Part42Safe

private def even13Group40 := even13Part44 ++ even13Part45
private theorem even13Group40Safe : Family 0 11 even13Group40 := appendFamilies even13Part44Safe even13Part45Safe

private def even13Group41 := even13Part43 ++ even13Group40
private theorem even13Group41Safe : Family 0 11 even13Group41 := appendFamilies even13Part43Safe even13Group40Safe

private def even13Group42 := even13Group39 ++ even13Group41
private theorem even13Group42Safe : Family 0 11 even13Group42 := appendFamilies even13Group39Safe even13Group41Safe

private def even13Group43 := even13Group38 ++ even13Group42
private theorem even13Group43Safe : Family 0 11 even13Group43 := appendFamilies even13Group38Safe even13Group42Safe

private def even13Group44 := even13Part46 ++ even13Part47
private theorem even13Group44Safe : Family 0 11 even13Group44 := appendFamilies even13Part46Safe even13Part47Safe

private def even13Group45 := even13Part49 ++ even13Part50
private theorem even13Group45Safe : Family 0 11 even13Group45 := appendFamilies even13Part49Safe even13Part50Safe

private def even13Group46 := even13Part48 ++ even13Group45
private theorem even13Group46Safe : Family 0 11 even13Group46 := appendFamilies even13Part48Safe even13Group45Safe

private def even13Group47 := even13Group44 ++ even13Group46
private theorem even13Group47Safe : Family 0 11 even13Group47 := appendFamilies even13Group44Safe even13Group46Safe

private def even13Group48 := even13Part51 ++ even13Part52
private theorem even13Group48Safe : Family 0 11 even13Group48 := appendFamilies even13Part51Safe even13Part52Safe

private def even13Group49 := even13Part54 ++ even13Part55
private theorem even13Group49Safe : Family 0 11 even13Group49 := appendFamilies even13Part54Safe even13Part55Safe

private def even13Group50 := even13Part53 ++ even13Group49
private theorem even13Group50Safe : Family 0 11 even13Group50 := appendFamilies even13Part53Safe even13Group49Safe

private def even13Group51 := even13Group48 ++ even13Group50
private theorem even13Group51Safe : Family 0 11 even13Group51 := appendFamilies even13Group48Safe even13Group50Safe

private def even13Group52 := even13Group47 ++ even13Group51
private theorem even13Group52Safe : Family 0 11 even13Group52 := appendFamilies even13Group47Safe even13Group51Safe

private def even13Group53 := even13Group43 ++ even13Group52
private theorem even13Group53Safe : Family 0 11 even13Group53 := appendFamilies even13Group43Safe even13Group52Safe

private def even13Group54 := even13Part56 ++ even13Part57
private theorem even13Group54Safe : Family 0 11 even13Group54 := appendFamilies even13Part56Safe even13Part57Safe

private def even13Group55 := even13Part58 ++ even13Part59
private theorem even13Group55Safe : Family 0 11 even13Group55 := appendFamilies even13Part58Safe even13Part59Safe

private def even13Group56 := even13Group54 ++ even13Group55
private theorem even13Group56Safe : Family 0 11 even13Group56 := appendFamilies even13Group54Safe even13Group55Safe

private def even13Group57 := even13Part60 ++ even13Part61
private theorem even13Group57Safe : Family 0 11 even13Group57 := appendFamilies even13Part60Safe even13Part61Safe

private def even13Group58 := even13Part63 ++ even13Part64
private theorem even13Group58Safe : Family 0 11 even13Group58 := appendFamilies even13Part63Safe even13Part64Safe

private def even13Group59 := even13Part62 ++ even13Group58
private theorem even13Group59Safe : Family 0 11 even13Group59 := appendFamilies even13Part62Safe even13Group58Safe

private def even13Group60 := even13Group57 ++ even13Group59
private theorem even13Group60Safe : Family 0 11 even13Group60 := appendFamilies even13Group57Safe even13Group59Safe

private def even13Group61 := even13Group56 ++ even13Group60
private theorem even13Group61Safe : Family 0 11 even13Group61 := appendFamilies even13Group56Safe even13Group60Safe

private def even13Group62 := even13Part65 ++ even13Part66
private theorem even13Group62Safe : Family 0 11 even13Group62 := appendFamilies even13Part65Safe even13Part66Safe

private def even13Group63 := even13Part68 ++ even13Part69
private theorem even13Group63Safe : Family 0 11 even13Group63 := appendFamilies even13Part68Safe even13Part69Safe

private def even13Group64 := even13Part67 ++ even13Group63
private theorem even13Group64Safe : Family 0 11 even13Group64 := appendFamilies even13Part67Safe even13Group63Safe

private def even13Group65 := even13Group62 ++ even13Group64
private theorem even13Group65Safe : Family 0 11 even13Group65 := appendFamilies even13Group62Safe even13Group64Safe

private def even13Group66 := even13Part70 ++ even13Part71
private theorem even13Group66Safe : Family 0 11 even13Group66 := appendFamilies even13Part70Safe even13Part71Safe

private def even13Group67 := even13Part73 ++ even13Part74
private theorem even13Group67Safe : Family 0 11 even13Group67 := appendFamilies even13Part73Safe even13Part74Safe

private def even13Group68 := even13Part72 ++ even13Group67
private theorem even13Group68Safe : Family 0 11 even13Group68 := appendFamilies even13Part72Safe even13Group67Safe

private def even13Group69 := even13Group66 ++ even13Group68
private theorem even13Group69Safe : Family 0 11 even13Group69 := appendFamilies even13Group66Safe even13Group68Safe

private def even13Group70 := even13Group65 ++ even13Group69
private theorem even13Group70Safe : Family 0 11 even13Group70 := appendFamilies even13Group65Safe even13Group69Safe

private def even13Group71 := even13Group61 ++ even13Group70
private theorem even13Group71Safe : Family 0 11 even13Group71 := appendFamilies even13Group61Safe even13Group70Safe

private def even13Group72 := even13Group53 ++ even13Group71
private theorem even13Group72Safe : Family 0 11 even13Group72 := appendFamilies even13Group53Safe even13Group71Safe

private def even13Group73 := even13Group35 ++ even13Group72
private theorem even13Group73Safe : Family 0 11 even13Group73 := appendFamilies even13Group35Safe even13Group72Safe

private def even13 := even13Group73
private theorem even13Safe : Family 0 11 even13 := even13Group73Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even13Complete : validMasks 23 13 = SparseEnumeration.sparseListed (even13.map Profile.word) := by
  decide +kernel

private def odd13Part00 : List Profile := [
  ⟨1423543, #[0x463261983a7c896028b6, 0x188b248802f9936d28b6, 0x8005b, 0xb20192208936f9976d28b6, 0x1812c7, 0x2a0883602b4aba9f2bb83a, 0x62992208b4a4d9762dbe6, 0x302ac7, 0x3823c3, 0x16ec1866028761197625936f98b6, 0x48424b]⟩,
  ⟨1803191, #[0x4d9c330c22f092608816, 0x8b9e25d88a2bce2f8802, 0x8034b, 0x46649c220cce2f09c205822, 0x18106f, 0x5983278bc608ce2f8976, 0x889c20ca320582338be2, 0x302b4b, 0x381867, 0x4020d3, 0xa422e45ce2f892605822, 0x5000a7, 0x581113, 0x4482af19271988a16ce2f8816, 0x6860d3, 0x704903]⟩,
  ⟨1805115, #[0x11259bc235c668086f08ce208816, 0x22e88c233881608916, 0x18f8916928225dce2, 0x100c07, 0xf1a2ef88c338a225d822, 0x201867, 0x659a4a8b91608c2338976, 0x3029d3, 0x2ea458061bbe338a2208976, 0xd6458268ba2200ce25dc22, 0x4841d3, 0x503923, 0x58018f]⟩,
  ⟨1808951, #[0xe20371988eb89024d802, 0x130c222e84e01ae240936, 0x80067, 0x8a92c224082ab880319936, 0x1810b3, 0x228ae0aac3088022e90330936, 0x282267, 0x2661db2a0aae223836408024dc66, 0x3833c3]⟩,
  ⟨1808955, #[0x7492308ae223cc25d8c200936, 0xf18329b8364a88e3093600c66, 0x803c3, 0x76c988e0aae3198e200936, 0x9b82a4aa4a38c664d802, 0x98b896f198e24d802, 0x16f1982a38802b8936, 0x302867, 0x38208b, 0x401837, 0x7482b08ac29b88e3880319936, 0x504a67, 0x58112f]⟩,
  ⟨1934263, #[0x1368b896e19c249bc25d802, 0x3864993605822f0a2e, 0x118f1926f98168b822, 0x100c27, 0xe19e25d93625802f0a2e, 0x201b4b, 0x2800a7, 0x258d67091649ca24d802f8976, 0x3830d3, 0x3219966458967880309ca2f8976, 0x48406f]⟩,
  ⟨1936187, #[0x34a45be338a2e888065d822, 0x45c26f98068b97608a22, 0x41806f0a2e88ce25d822, 0x100b87, 0x18018f, 0x9ba0309be25d822, 0x222f8c2608976, 0x11008a4a5dce2, 0x383037, 0x40298f, 0x22680c268bbe208976, 0x504ca3, 0xd2a024da2e30be208976, 0x605867, 0x69bbe28b90608a0309976, 0x706967, 0x78212f, 0x1209169ba021bbe24d80608976, 0xba8c24abe2d282680ce200976, 0x908967, 0x988123]⟩,
  ⟨1942453, #[0x36ad9ca2a380a1182a5d896, 0x3864dbc205ca20a8ba11896, 0x80133, 0x386f0936318b625846, 0x367288c6a3846, 0x29031bc328846, 0x282387, 0x31bc22da8e25846, 0x38334b, 0x401c27, 0x8bce2d982aa38965d846, 0x504a2b, 0x386d9ca24d80a5d8462582a, 0x60594f, 0x681127, 0x12629a8f09ca202bc20a9762585a, 0x78712b]⟩,
  ⟨1947703, #[0xb6daa8e08806b8902, 0x4a200b6ab8922, 0x11938802b8922, 0x100c83, 0x18ca24d80240ae2, 0x20182b, 0x280037, 0xf98b218aea009224dae2, 0x383077, 0xa6f98062d8224d9225dae2, 0x4842c7, 0x4baea0d83a01ae20897640936, 0x5853c3, 0x24ad98b6018360eae25d82240936, 0x68616f]⟩,
  ⟨1947707, #[0x4b836ba806b883a5d8e24d822, 0xb18f21981238822b8ca2bb936, 0x80133, 0x660980274936baae2, 0x290198267480328ae2, 0x201c27, 0x19aea38822b883a5d936, 0x302acb, 0x16748c2bb922b882328936, 0x403b67, 0xb18127486638ae208aee4dca2, 0x504933, 0x5813e3]⟩,
  ⟨2574135, #[0x6e01ba71189aab84680976, 0xe9c46ab8021ca02, 0x4444600a221caae, 0x100973, 0x3a7118061c84688aae, 0x20182b, 0x11886e11c46aba020189a, 0x302923, 0x380263, 0x199128886e00c625d89aabc46, 0x484347, 0x346408664a89b18c46aba0200976, 0x585167]⟩,
  ⟨2574139, #[0x5a95718a6a3d976ab8c20089a, 0x3b9569a8c31887a268f600976, 0x80167, 0xe9a6a3d8025daae3089a, 0x118e2a6a3d87a0089a, 0x3a69a8f6ab8023089a, 0x282067, 0x3018eb, 0xee9a80230ba62687a5d8f6, 0x403967, 0x3b86f08ba6008c23d87a26976, 0x504923, 0x58118f]⟩,
  ⟨2575927, #[0xb20daa21e90218a4b18a6e00aee, 0x3a6a88021ea431190218aee, 0x187a40822a8a4ae9aee, 0x621eaeee9a42, 0x21001aaebba42, 0x201aeb, 0x189021eaef18a42, 0x302833, 0x15608a4318806abaee, 0x40384f, 0x481263, 0x500837, 0x2a222c6201a4240c461eaee, 0x592a18902bba431887a, 0xa618aa25580318aee, 0x22558064aa4318aee, 0x787263, 0x80684f, 0x886037, 0x9059cf, 0x980287]⟩,
  ⟨2575931, #[0xcae60592a1ec62088f630aee, 0x4880eb9aaea88c208c62bb8f6, 0x80037, 0x364aace1eba6bb8c2088f6, 0x108ba64a87a088f630aee, 0x1901e92a00ba63daee, 0x2ae4aba6088f630aee, 0x30282b, 0x382037, 0x401a63, 0x48aa3088023088ae987abb8f6, 0x504833, 0x581287]⟩,
  ⟨2581815, #[0x298665c8224c86eabc46, 0x6599324887b11822, 0x4086214aae4cc46, 0xa4122088121ec46, 0x181007, 0x2008a7, 0x2803a7, 0xa6199724c8221baae5dc46, 0x38322b, 0x1ce1c9721887a1197691c46, 0x36201822409729187a5dc46, 0x504957, 0x584367, 0x362b38a6198125c86e0887a8cc46, 0x686347]⟩,
  ⟨2583607, #[0x118836aba8691802bb9020e862, 0x73c621ea46a186311902, 0xc62ab90218a46a1c46, 0x10084f, 0xa42461887b11902, 0x18a46aba8711902, 0x2822e7, 0x218a4640a86abc46, 0x38304f, 0x1ce9187a1890311a86, 0x24086291aaf11a86, 0x50484f, 0x5840b3, 0x601ba7, 0x68012f, 0x1ca4718802ab976a190218c46, 0x1cf18a46a187a5d86311902, 0x318a46a1aae5d90218c46, 0x88804f, 0x90792f, 0x9872cb]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part00Safe : Family 1 11 odd13Part00 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part01 : List Profile := [
  ⟨2583611, #[0x4896b08b6a918c25caee0883a, 0xd9802918365d8c25c87a0e826, 0x802cb, 0x138c203a86ab82718c46, 0x10908b6a03822, 0x286dac220883a, 0x282343, 0xa860eaae38c22, 0x383157, 0x12230a860e82308aae, 0x48402b, 0x501ba7, 0x60d8e2a1c621e8220ea46, 0x605a4b, 0x3b80291a8630c621e97711826, 0x706acb, 0x781363]⟩,
  ⟨2839399, #[0x346598561ab8aea816ca94309862, 0x346ea816ca97211c2650862, 0xa6a2994218ba65db2a, 0x158a6e294205862cabaa, 0x181347, 0x200877, 0x82062ea80309ba6ca942, 0x44802ca94218bab09b8a, 0x383347, 0x34629baa5087a18802cab8a, 0x484167, 0x5029a7, 0x580203]⟩,
  ⟨2847079, #[0x346c1c225d86ae28620e8021e942, 0x18a0abaa23c260083a1bb8a, 0x105c88f09942, 0x1721886a1bc26, 0x18102b, 0xa96ee280250c26, 0x282053, 0x6200b8a5d86a1bc26, 0x38322b, 0xa88e009760ec26e286e, 0x484167, 0x5009af, 0x44b0a0a8025d83ae294223c26, 0x605b47, 0x68028b]⟩,
  ⟨2847083, #[0x3ab66e98f641826ea8d61e802, 0x22a099060abaa3dc2600b8a, 0xea1b96eca90600baa1eb8a, 0x100b67, 0x180303, 0xa86a0e8021bb8a5dc26, 0x220ce0086e5db8a3dc26, 0x302963, 0x3809af, 0x58b0a4482a098025dc263db8a, 0x484347, 0x50228b]⟩,
  ⟨2847085, #[0xc182a58826ea8f6e281611c26, 0xc082a5882611baa05b8a3dc26, 0x80347, 0x2a29baa098163db8a15c26, 0x2896ee283a0981615c26, 0xe28f62985609c26, 0x6238a118263dc26, 0x302963, 0x2a0983a5bb8a15c26, 0x4038cf, 0x4820eb, 0x5019af, 0x162c0baa11816e28263dc26, 0x2a29826ea81615b8a3dc26, 0x6860cf, 0x705b47, 0x78128b]⟩,
  ⟨2847086, #[0x346d986e11862ea962e28163d87a, 0x1008e65d85658b8a06863098f6, 0xe62986215baa05c263db8a, 0x3384229b8a1b8f709816, 0xe99623586e3dc26, 0x20cee986e3dc26, 0x2820a7, 0xe658856e98d63dc26, 0x383047, 0x4018eb, 0x4811af, 0x500913, 0x58028b]⟩,
  ⟨2944279, #[0xaa9c662b861e95601ca22e822, 0xbbb432098a0e93604822, 0x18b42bb83ab3802, 0x2eed08120e822, 0x14818baa00ca2, 0x2018d7, 0x281133, 0xd626bab28ace00936, 0x383227, 0x400867, 0x20ae18072098a4d83a088ba, 0x50492f, 0x5803a3, 0xd08060d957289362e822, 0x2cb4219937288ba1b822, 0x706b0b, 0x100d8d60ec822e9564d822, 0x807a0b, 0x8aa3, 0x9062a7]⟩,
  ⟨2982839, #[0xe18ae8b9e25dbc24d802, 0x110f1be62b8025d936, 0x3c69b976e1802789f2, 0x100a23, 0x180483, 0xa7289e2f0b862b97709802, 0x28212b, 0x3589a788a62bca2f880309976, 0x3830d3, 0xaa358a6268ae7880328be25dc26, 0x48406f]⟩,
  ⟨2991029, #[0x38ad9be6029764d82a25846, 0x3c28880b099760abe625846, 0x8022f, 0x3c22dbe6258c64d846, 0x26b869b82a4d846, 0xa202b09be625846, 0x282307, 0x301a2f, 0xe2b660a896f99764d846, 0x403a2b, 0x38ad9be6029762582a4d846, 0x50494f, 0x581127, 0x88b8af0be70980a5d82a25846, 0xe2966f0be6028960a97709846, 0x706927, 0x78612b]⟩,
  ⟨2999143, #[0x72972f98462e81ae894309862, 0x38a1b8a618a6e00ba3098ba, 0x92298021b8d6e88ba9bc26, 0x100973, 0x180387, 0x72a2211ca250baae886206c26, 0x1428b8a618ba309a6e008ba, 0x221ca008d6e88bb09a6e, 0x298021bba2188ba9bc26, 0x403947, 0x483173, 0x502b87, 0x5821a7]⟩,
  ⟨3001623, #[0x898362cace1b87a18ca2008ba, 0x2ce0d87a7186e18803288ba, 0xb20664d8bb28802, 0x269360d8bb28802, 0x181063, 0x621c9361b8022eca2, 0x28230b, 0xd9c61b8621e8022eca2, 0x38312f, 0x400bc7, 0x4803a3, 0x1c60d87ab395618803288ba, 0x85587a2eca2, 0x1c558bb28822, 0x68604f, 0x81e956b38ba, 0x55c262e822, 0x414262e822, 0x8882e7, 0x90784f, 0x987483, 0x6600ace1e8b3288ba, 0xa8a0d7, 0x199c61eace00ca2558ba, 0xb8b227, 0xc05b87, 0x22a22cca21e8ba, 0x1cb9aa22e822, 0xd86a2f, 0xe0d04f, 0x66008b2a887b288ba, 0xf0e8d7, 0x20b098b219aa2008ba, 0xb30986e2e822, 0xd90acf, 0x2206f098022c8ba, 0x119120b, 0x1210063, 0x128fc83, 0x1c61eacf28802558ba, 0x88a0c262c86e008ba, 0x1413a2f, 0xb39c61e86600957288ba, 0x15148d7, 0x1593227, 0x160cb0b, 0x1685383]⟩,
  ⟨3001627, #[0x72aaa8255a2e1ebaa088c2038f6, 0x89aa255c821e82230baa038f6, 0x8b8ea08ae61e8e23d80e, 0x3a8228b8c2b987a038f6, 0x1810d7, 0x22eb98e30984a3d80e, 0x1293655c82038f6, 0x8204a03957098f6, 0x3832eb, 0x402a27, 0x899561982203c268b8f6, 0x5048d7, 0x582283, 0x600b87, 0x680383]⟩,
  ⟨3001629, #[0x3a2aa8eaeaa2e099363d84e2880e, 0xc2ae63a8e328c261380e2e882, 0x2e653ca220936128ba, 0x8294e209362e84a, 0x42e620c262e84a, 0x2018e3, 0x2812eb, 0xa88e220ae72884a4d8ba, 0x3832cf, 0xe2b9ca23a8830984e038ba, 0x4841c7, 0x500b87, 0x580383]⟩,
  ⟨3026157, #[0x44261882b2ca211aaebb81a, 0xa0c432898620b6a1581a, 0xa41872884606b6a, 0x619af2885606b6a, 0x181443, 0x1aa0d88328856da81a, 0x28202b, 0x30082f, 0x3802a7, 0x2a986b2c4220846bbaae06ca2, 0x4840e7, 0x1625590aa0c461588206aaf18aee, 0x5851a3]⟩,
  ⟨3038263, #[0x36b98521dca2a8aee4088e01aae, 0xb98661d9020088ebbaa328aae, 0x1aa32890223aae, 0x8400640ace23aae, 0x1813a7, 0x2e2b38072890223aae, 0x2822e7, 0x6b388eb890328aae, 0x52b880623902b3aae, 0x403ba7, 0x48304f, 0x5229806b3ae24888eabca2, 0x5850b3, 0x600a8b, 0x680213]⟩,
  ⟨3038267, #[0x4887728ae623aa2bb8c200aae, 0xa187648ca2a888eea80230aae, 0x8028b, 0x19ae61d8e22380328aeea8aae, 0x2e6488c21d88e00ca2a8aae, 0xe98f603822abaa2, 0x11880238aae3daa2, 0x302957, 0x1daa200aae388f6, 0x4602203aa2ab8f6, 0x484027, 0x503973, 0x5c9221d802308f6a8aae, 0x60582b, 0x682287, 0x701a8b, 0x7810f3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part01Safe : Family 1 11 odd13Part01 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part02 : List Profile := [
  ⟨3040567, #[0x166d8ca24098a088121ebaa, 0x2881c902b383a08812ea87a, 0x803a7, 0x1188d60e8528a87a2690204baa, 0x181067, 0x346199025ca46b383a0089a1ebaa, 0x282343]⟩,
  ⟨3042359, #[0xdae6a8852bbca204aae40862, 0xda46b3a8600aef2890218aae, 0x800b3, 0x462a8a860ebaa04aae18902, 0x29a864c862a892328aae, 0xa192218812a8bab28aae, 0x282443, 0x30184f, 0x842cea1baaab86204902, 0x31186291902a1aae, 0x12b3c4618a8640aae, 0x504acb, 0x58404f, 0x4ea186204ace40baa0eaae, 0x6860b3, 0x703ba7, 0x78112f]⟩,
  ⟨3042363, #[0x11192318a4603a86bbaae30822, 0x9192203acf28a86bb8c2ab822, 0x802cb, 0xe82318a46ab8e2, 0xe2da8520e932, 0x1838852da83a, 0x282013, 0x301ba7, 0x16a0e822abc62918e2, 0x403ae7, 0x5ac62aba460880e38baa, 0x504c47, 0x4624880ea1a46ea8c2ab822, 0x60582b, 0xf65aaa31880eea822ab8e2, 0xf28922a1aa2ea8c208aae, 0x78702b, 0x806acb, 0x88112f]⟩,
  ⟨3044407, #[0x1c83a5cb02ab862ea80240ace, 0x122a2b021883a00b6aeaace, 0xe85248aaec0ace01baa, 0x1104880614aae0eace, 0x614aae4883ac0ace, 0x201b47, 0x281213, 0x300b63, 0x3803a7, 0x1c83ac0822b397201902abbaa, 0x5c8120e822c0ace4887a, 0xa608ca248806b3b02, 0x52238062992328b02, 0x605933, 0x68502b, 0xa62380614ca2c0922b3aae, 0x787363, 0x804a13, 0x88416f]⟩,
  ⟨3044411, #[0x128a8a488c2c080eb387aea822, 0x2100392230ace5cbaaab822, 0xe198e2ea822abb025cace, 0x100b47, 0x180363, 0x1c83a01b025caaeea8e2b3822, 0x120e866c082238aaeea972, 0x3b8722387a0097238baa, 0xc080e1982238aae5cbaa, 0x40382b, 0x48332b, 0x502933, 0x58216f]⟩,
  ⟨3258551, #[0x7a82ef880abab4a1983b48822, 0xa20360e8b608b4a02d22, 0x3480a0ebe208aead2d22, 0x10082b, 0xa6198aaf88225dd022db4a, 0x201ac7, 0x28012f, 0x7a902f8d0219b4a5d822, 0x1027a836d2d025d822, 0x10219b4aa39760883a, 0x4841f3, 0x50396f, 0xa634be22a976088b740b4a, 0x60592f, 0x7a8a601be2488b60897740b4a, 0x706813, 0x78324b]⟩,
  ⟨3267127, #[0x2cace458229a8ba488065cd02, 0xb08321d8220d9165c8ba01d02, 0x802e7, 0x22458769a9222e8065cd02, 0x18ba22e8021dd025c922, 0x26102e8d2201972, 0xe88074088e40972, 0x302a4b, 0x222e92201ba25cd02, 0x40384f, 0x4820a7, 0x501a13, 0x2b822e09029a8765c807408ba, 0x605ae7, 0x681207]⟩,
  ⟨3353915, #[0xee8aa264b8121bc67088c208d02, 0x3b92e449321ba8e01c6608d02, 0xee04a270886e0ac6608d02, 0x2900dc069191208d02, 0x23301a8e918c340822, 0x201867, 0x44c664c86e01a8e08d02, 0x302923, 0x381107, 0x400873, 0x4800eb]⟩,
  ⟨3360571, #[0xee44a62e986f4882a3d89a00c22, 0xe9aaeb38f600a6a3089a, 0xabc669a91680802, 0x640f74891600c02, 0x181173, 0x38b488f630a6a0089a, 0x282067, 0x3008eb, 0x12aab82a5d91708822e98f6, 0x403967, 0x41a621bba74882a26803088f6, 0x504923, 0x58018f]⟩,
  ⟨3368251, #[0xd896ab3c660486ea3d0230822, 0xab8c291c6700822, 0x642463082348c02, 0x100973, 0x38a918e348c220a822, 0x201923, 0xa812d08221bd0319c22, 0x302b47, 0x125d82a4486e5c82340c22, 0x403a2b, 0x480073, 0xea5581259912a982b08c6608d02, 0x5850ef]⟩,
  ⟨3368299, #[0x2a6e297609c234082a0086a, 0x243a748c221a82a, 0xe2d2209c223386a, 0x1008e7, 0x26abc660086a0ac22, 0x201853, 0x158260582b40b8a1ac22, 0x302a2b, 0x380073, 0xa984aab82633913198163dc22, 0x484347, 0x3463aaa6ab90609c663d8030882a, 0x585167]⟩,
  ⟨3376055, #[0x1019c3409261689b08816, 0xf09c2e29270882340816, 0x80233, 0x223018667089b4085a05c22, 0x1810d3, 0x88923198627085a05bc340c22, 0x28206f, 0x4622e169274089a05c22, 0x1189a8882a05b8b40c22, 0x4038d3, 0x22889c2f086605b8b40c22, 0x50492b, 0x582113, 0x603103]⟩,
  ⟨3378071, #[0x2330186e089e201d030882e, 0x12f01866088ba02c234082e, 0x800af, 0xf0926169c218c670880a0bd02, 0x18112b, 0x11984e01c224d82e, 0xa200613d230882e, 0x302a2f, 0x5a0192f40c670882e, 0x403bc3, 0x2684e2a86719c234082e, 0x50486f, 0x3c2788622a80319d030882e, 0x605a4b, 0x70926f08222a80719c234082e, 0x70692b, 0x782227]⟩,
  ⟨3381815, #[0x3e2cab4b19ac2408064d822, 0x16e9bc6601c2208ac24d902, 0x8024b, 0x928aeb090218b2b0880319936, 0x1810b3, 0x5b82319c2201ae240936, 0x2634a40c064d802, 0xd280223c064d922, 0x38324b, 0x8e13c0601ae240936, 0x484067, 0x502837, 0x2a92c224a90200a6f19936, 0x6058b3, 0x2c82a23ac3088029b90319936, 0x706a67, 0x78212f]⟩,
  ⟨3383735, #[0x1c301812a39121689a19d02, 0x19026be270d028c802, 0x9a7085af8a3219d02, 0x1008d3, 0x18a64989b4085a8cbe2, 0x201933, 0x28022f, 0x1f24c8024486626b8aa383a, 0x166018b68c89a1698b40c22, 0x4039e3, 0x48322b, 0x5dc06019c2a3922d289a16d02, 0x4c8a62d80a19a32f889a16d02, 0x60582f, 0x68506f]⟩,
  ⟨3383771, #[0x3a86b0889a0e8e68cb8a4d802, 0x1f28a932e2a32099ae0e802, 0x11340b8a6b81260826, 0x44d02f8b8a60826, 0x4502608268cbe2, 0x201a2f, 0x2811e3, 0x4c9a28cb8a00be340826, 0x383057, 0x4008eb, 0x480307, 0x1268a8c2d289a399ae0e802e2d22, 0x5850d3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part02Safe : Family 1 11 odd13Part02 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part03 : List Profile := [
  ⟨3387611, #[0x306c9b4a1a9b2688670180209d22, 0x339a2499f209b4af89b200c66, 0x6203a1ab4b4882600c06, 0xe9263989348b4a00c06, 0x1812c7, 0x560e866d2892048e748c06, 0x2820c3, 0x300b27, 0x3801eb]⟩,
  ⟨3388507, #[0x28a91876f88e28286600d0224c66, 0xd980e559366c86a19a0a08c66, 0x39932009b24dc66, 0x240e64c8026cc66, 0x1812af, 0x1366c85719932198e6, 0x2820c3, 0x91956198024daaa6cc66, 0x383323, 0x2465587619a0a089366cc66, 0x4840ef, 0x500aa7, 0x580327]⟩,
  ⟨3452359, #[0x1e61c82e0e9562db8618d22aa802, 0x60b8655aee1a86340a2eaa802, 0xa99560d8b633d22aa802, 0xa16862aaa2e0dd22, 0x3881b83600863488b6, 0x201a27, 0x28109b, 0x20e609568bb8618d2200aaa, 0x3831c7, 0x4009e3, 0x480283]⟩,
  ⟨3487927, #[0x138b20bb67118662aaea25d22, 0x4b846058ab118661daeb48896, 0x80013, 0xb096e11806258762dc462ad22, 0x2ab28020daea25d222a876, 0x2101186602a8e25876bad22, 0x28202f, 0x301927, 0x381307]⟩,
  ⟨3507127, #[0x3e24d89ae2816, 0x108f989a05a2e, 0x801f3, 0xf8d02e292626816, 0x1810bb, 0x136f092605822f9a2e, 0x28205b, 0x458224d9e2f8a2e05b4a, 0x38326f, 0xba11be6f082a05b4a4db8a, 0x4840d3, 0x8966459e219be205d22d2b8a, 0x58512b, 0xaa19d0270b8a5d802d2bc2, 0x2e8225986740816e2bc2, 0x888067092208d025dbe2, 0x787033, 0x806897, 0x588903, 0x90606f]⟩,
  ⟨3509143, #[0x3c20d8aa8bb4b488061382e, 0x2434af8a2e0184f4882e, 0x18b4a02a2f48be21382e, 0x100833, 0x18009b, 0xab408622eb4a8b802f882e, 0x3c278863488aa00a2ef982e, 0x3028af, 0x38224b, 0x7886ebabe6198b348802d282e, 0x12618a2e1380af8b4b4882e, 0x6213be6ba8b202b4b4882e, 0x58512b, 0x60489b, 0x6841c7]⟩,
  ⟨3514807, #[0x12a383af084748866e2b4a, 0xf0a8e19b4a11a2e2e83a, 0x28e2dbc20e86600b4a, 0x59b06f98b6d2802, 0x243c22d83a00b4a, 0x201b87, 0x281063, 0x3009e3, 0x3801f3, 0x788065998a2684748b8af9b4a, 0x48422b, 0x599e2f0902f986608d22d2b8a, 0x8a8a60289a16be619d222db4a, 0x605813, 0x68506f]⟩,
  ⟨3515287, #[0x22225be20c83ad98660082e2dd22, 0x3af88aa19802d2d220b8b6, 0x34b4a0ba8e008b6, 0xa40d29b8022d82e, 0x181387, 0x62d28aa00be60b8b6, 0x282033, 0x19be20e8aa00b4a0b8b6, 0x38312b, 0x4009f3, 0x4983a18832008b6f8b4b4882e, 0x504a23, 0x580307]⟩,
  ⟨3515317, #[0xf08aa4cb8b48be6058961182a, 0xe25228ba8e0582a25846, 0xe2b6625d22a382a05846, 0x100bc3, 0x18aa3b66e280a258474882a, 0x20194f, 0x280127, 0x22aa38ae22b674880a1682a, 0x2038a7, 0x4982ef0be6d288a0282a16d22, 0x484223, 0x50312b]⟩,
  ⟨3516183, #[0x3ae1862988b61baaa00d22, 0xe8b60c86348aaa98802, 0x660e8322da6200d22, 0xa40668a8b60083a, 0x19956988020e8b6, 0x20186f, 0x28136b, 0x3008af, 0x3803e3, 0x4a862f9916aaa620c8b600d22, 0x4843c3, 0x80be69895619aaa22d22e2802, 0xa3862aa98a0e8b64583200d22, 0x605bc3, 0x685247]⟩,
  ⟨3516231, #[0x3c26b98a1b86a0eaaae286348802, 0x6b87251aaa1ab8a0e86348802, 0x1ae0c86a0ea2f488ae18802, 0x190f88b60e86348802, 0x3e21b8b60e8cf48802, 0x201833, 0x108e1a2eaa86200d22, 0x326b8628baaa00d22, 0x383147, 0x402a6f, 0x481203, 0x500aa7, 0x5801a7]⟩,
  ⟨3516599, #[0x36aa39764c83a349022d896, 0x2ca298222a8ba34be6d28b6, 0x8005b, 0x2a08922a39f2ba83a5db4a, 0x622a9f25d83abab4a, 0x8348aa5d83ad2aea, 0x28236b, 0x4d8d2089225daea0eb4a, 0x383047, 0x401be3, 0x481127, 0x386119325d8b63483a2a896, 0x2aa39f208922ba83a5db4a, 0x605927, 0x4b806088aa0d9f25daea0eb4a, 0x706813, 0x7853c3]⟩,
  ⟨3516823, #[0xa3bc219b4b488220e80aba82e, 0xa392e0883a19aeb48b4a0282e, 0x801e3, 0x66e1a2e028234883ad282e, 0x1986e08d22ba83a0bb4a, 0x198aa2e822d2a2e0b83a, 0x282137, 0x301a8f, 0x3e2198220eaea02d220bb4a, 0x88660283abad220bb4a, 0xa20222d80a0bb4a, 0x168662aa2ad28b6, 0x5850d3, 0x221980aba82e0eb4a, 0x6861c7, 0x704937, 0x78428f, 0x8039e3, 0x881307]⟩,
  ⟨3516851, #[0x3c26296613932f980625d2240aea, 0x59b6a13be68b9320197625902, 0x1888abe601d2208aea40b4a, 0x18a70be60190208d22bab4a, 0x181167, 0x200927, 0x280307]⟩,
  ⟨3517719, #[0x3e26283a1baea1880348aaa, 0x620083aba98aaad22, 0x60883a62aaa2dd22, 0x100a4b, 0x195608d226283abaaaa, 0x201be3, 0x280247, 0x6286e188020eaeb48aaa, 0x21983a1baeb48aaa, 0x11800866aa86eba83a, 0x484137, 0x503a83, 0x1c62e8066295740822aaaea, 0x605a47, 0x68328f, 0x1883a00d22baaaa, 0x5206348802aabe6, 0x807a4b, 0x60e822ba98b48aaa, 0x908873, 0x148a82aa83a08aea, 0x14883aaa98aba822, 0xa8a073, 0x6262d220e802aaaea, 0xb8b013, 0xc09a8f, 0x8aeaaad220e98a, 0x14898a0eaea4c822, 0xd8d227, 0x620083a62aab48aea, 0xe8e013, 0xf01a8f, 0xf8c92f, 0x28e62862ba83a0086eaad22, 0xf90a47, 0x11102a7, 0x11873c3]⟩,
  ⟨3550439, #[0x2ca168cf40c42bb8961a80a, 0x1420aa821aaee0089718d02, 0x80037, 0x4061686aa882b48c422580a, 0xa24620ac474886a02896, 0x55c6233c46009e625d22, 0x28205b, 0x301a83, 0x3812a7, 0xb20d85a7982f408cebb80b18896, 0x4841a3]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part03Safe : Family 1 11 odd13Part03 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part04 : List Profile := [
  ⟨3550445, #[0xa0d031883616aee28896, 0x8236abb83611896, 0xda8ce0d846bb896, 0x10082b, 0xa340acb1085abb896, 0x201aa3, 0x2800b7, 0xb2d03188ce6185abb896, 0x33d02b298616c42bb896, 0x4038b7, 0x4831e7, 0x79a820d8a216d0318aee02896, 0x5850e7, 0xb20b9aa0d8ce1580b40c62bb896, 0x6861a3]⟩,
  ⟨3550663, #[0x6b98a8ca0e5586b1886340802, 0x1860b85a2dd028cc4202862, 0xa406f408b60091218836, 0x1189120d957409e218802, 0x1811e7, 0x200a83, 0x2802a7, 0x2c98a78c6616d0244c421880a, 0x609aa158b60bd028c80b10862, 0x403aa7, 0x4831c7]⟩,
  ⟨3557179, #[0x72e9ace448f608a6aab806, 0x2ae3aba69a91680802, 0x90b3a029ad2200916, 0x100973, 0x80ba6abace9a8c20089a, 0x201867, 0x28016b, 0x3a68c9169aaaeb38f608806, 0x32e98f7488c29aace26802, 0x40396b, 0x483123, 0x1224182ad189aaba6ab3c663d802, 0x585167]⟩,
  ⟨3561015, #[0xa9562bd0245a669a88f19802, 0xa8ae40ba69a88eb3b2b48802, 0x801cf, 0x15718a66238462b80748a6a, 0x18803408ae908329ac66, 0x288408af1088f48802, 0x3211a4201b469ad22, 0x30282b, 0x3823a7, 0x401a07, 0xa6d1ace9a88f1992340802, 0x522390319ace2ba6a01d02, 0x58502b, 0x6049cf, 0x68128b]⟩,
  ⟨3561019, #[0x4621ca66098c2d1d229a802, 0x46645aae01a6ad1822, 0x188ca80718aaed1822, 0x1008f3, 0x1c8c3408325aa6b19802, 0x201957, 0x280207, 0x172ca826b386600a6ad1d22, 0xc21c82600c66b3b464ad02, 0x4038f3, 0x4830ef, 0x731888ed18c299d229a802, 0x2619aae5a9163dacf19802, 0x6058f3, 0xa88a488f69a916d1acf48802, 0x7068ef, 0x785243]⟩,
  ⟨3568695, #[0x738725cc461880240b0348ace, 0xa2a1229922c0ace00d22, 0x29922a382201acec0d22, 0x10082b, 0xe822a3922b380748b02, 0x461ce1892311b0200ace, 0x28207b, 0x301b63, 0x3803a7, 0x2af118a6c0ace23c6600922, 0x72ab86311acec080240c66, 0x50482b, 0xa65cc4623acec0d2200922, 0x1ce088065cacf1192348b02, 0x68602b, 0x705a8b, 0x78416f]⟩,
  ⟨3568699, #[0x3b872a3d02018e2c0ace08c66, 0x3624880ec0acf118c208c66, 0x20830826b3c4600c66, 0xe219823118eeb2c66, 0x181077, 0x3b86638c4608acec0c66, 0x282347, 0x300a8b, 0x38036b, 0x32aab866038f2c08e208c66, 0x120eaae19a8e088e2c0c66, 0x504a8b, 0x580133, 0x60416f]⟩,
  ⟨3572663, #[0x2327093701866f9802, 0x8c8664d92af9802, 0x12a0ad02d2802, 0x1992b4885a, 0x1021661985a, 0x201937, 0x2810af, 0x300b87, 0x380463, 0x88b864a8ae0ac0740802, 0x4840bb, 0x52288c06f992a19802, 0x148966f9c0619802, 0x12b4886710802, 0x286b87, 0x706463, 0x7859e3, 0x19802f99368b89a, 0x8406600c4226d22, 0x908c63, 0x66e19e3018034089a, 0xa098bb, 0xa8808b, 0xb05097, 0xd28661b8bae19c226c0600d02, 0xc0b8ab, 0x4088bb864d8062682e, 0x98d047, 0xac428880226c060bd02, 0xe0d8bb, 0xe8b0a7, 0xf0b913, 0xf8c903]⟩,
  ⟨3574643, #[0x4a9a60daeed2c06089ab40806, 0x4ab4a4dc0648aee6a8226c806, 0x80147, 0x226bb83701d021a85624806, 0x8983748c061586a24806, 0x562493601c0644b86, 0x8438644d2224806, 0xe19134889215806, 0x38304f, 0x402c63, 0x482203, 0x50192f, 0xd2b86bb9228885740c0624806, 0x605947, 0x681107]⟩,
  ⟨3574679, #[0x96bb84e4a92710833018060bd02, 0x2ef10a221b863018034082e, 0x86f019e310d021882e, 0x63e62ac06138634882e, 0x181127, 0x20092f, 0x7186ebb86310927018034082e, 0x3029c3, 0x380227]⟩,
  ⟨3575239, #[0x38719aaa6887255d020b802, 0xdc07408aa83802, 0xaa83c4340802, 0x290558021cd02, 0x181387, 0x200a2f, 0x3748c062aa0e0b802, 0x302aa3, 0x60c062aa0f1082f48802, 0x4039cf, 0x480227, 0x101837488022a862, 0x4200255c4348862, 0x605a2f, 0x68289b, 0xdd2301a0e2a82e18802, 0x7872a3, 0x73018aa6882f1086200d22, 0x8881cf, 0x905097, 0x386899e3188734082e55802, 0x1c661c66839560bc4340802, 0xa8a1cf, 0x2e9c60da0e0b9574086318802, 0xb8b097, 0xc099e7]⟩,
  ⟨3575495, #[0x2bbe6a88b3188ab4891600862, 0x82c67108b245d0200862, 0x820ae2cc624580340862, 0x100b87, 0xae2cc67109162a85618d02, 0x201833, 0x2801a7, 0x2baa3199162ac422c86340802, 0x2b9a2799162ac430180218d02, 0x4039a7, 0x4831ab]⟩,
  ⟨3580343, #[0x1262dc424da320186e0ea2a2685a, 0x1109122e9366285a8b83a26806, 0x28ed283a16d228b8062698a, 0x442da83a0a98a8c802, 0x442daa327089a62802, 0x201863, 0x5a019c262c4226d22, 0x1100183a1698b4889a, 0x38328f, 0x402913, 0x481407, 0x5009e3, 0x580103]⟩,
  ⟨3581383, #[0x3a2d86f10d221c82e008ce, 0x22a1b9a244c421cd2233802, 0x80407, 0x3e655d22188b600872, 0x15618c4268d221c802, 0x2019cf, 0x2085580218c421cd22, 0x1561c862009a310d22, 0x3831cf, 0x402a2f, 0x3e6159a21cc620b8ce02d22, 0x504a2b, 0x581097, 0x386aa9562dd021a87233802, 0x466689560bd031087233802, 0x7069cf, 0x6283a558b74886a26c4233802, 0x807897, 0x8861e7]⟩,
  ⟨3588979, #[0x136e989a1aa326cb8600866, 0xe0b469a9b20086b48866, 0x8209ad186a00d22f9866, 0x1009a7, 0x180463, 0x8bb82d1852f986a4889348806, 0x282147, 0x34a6cba622d221ab8619802, 0x3464aacf1986ae086740802, 0x403a6b, 0x69b4a0c86a22ba619be748802, 0x50486f, 0x583167]⟩,
  ⟨3596659, #[0x34662c621a83ae186e26d220a802, 0x44b620482b4892208be6, 0xa4022e8be604922, 0x4c90208ba20abe6, 0x1810cf, 0x524c82a1ba3226be6, 0x282343, 0x300937, 0x52629120a812f986e26d22, 0x403a2b, 0x8ab4a4083ae189a0482a15d22, 0x504967, 0x580173]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part04Safe : Family 1 11 odd13Part04 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part05 : List Profile := [
  ⟨3605431, #[0xa9268cd02598170885a, 0x349e3008af1896740802, 0x80467, 0x26f0197670c227c92626802, 0x181063, 0x8c86678c065989a1681708d02, 0x28206f, 0x1c219c6300a234085a26816, 0x118867008174085a88916, 0x118168167c9270889a, 0x5b01c468889a059f2, 0x504c67, 0x584063, 0x6038a7, 0x682113, 0x703103]⟩,
  ⟨3606247, #[0x17668d021cc6290c0218802, 0x1a69b9ce9087218d2200c22, 0x8038b, 0x101a6f489a30891690862, 0x8226f0196308d2245862, 0x201987, 0x26e68c061cc234886200a42, 0x302857, 0x38102f, 0x321596290c06458169bd2308862, 0x484147]⟩,
  ⟨3606327, #[0x1ce8c86701a621b89a80c2340802, 0x5ac065d91740c221b86200a22, 0xe2c029880740a021c846, 0x87308aae5da02, 0x2607300d2200a22, 0x201a63, 0x4230187208d0205a02, 0x302c67, 0x381063, 0x4065dc234086e0a89a00a22, 0x484123, 0x5008af, 0x5800a7]⟩,
  ⟨3606331, #[0x8c92b01a624580740c2280822, 0x724ac065dc2230d0280822, 0xe2c0205d020a91688822, 0x101d2245c4600a22, 0x2611700d2200a22, 0x201c63, 0x38b11d223089a00a22, 0x302867, 0x3810eb, 0x40080f, 0x48018f, 0xee8cc061b8c29889a80d0308802, 0x585123]⟩,
  ⟨3606375, #[0x112738731995615a2308d0205862, 0x1771896700a034087218802, 0x101aaf118561c81688862, 0x10e2c474887288862, 0x40711d220a87200a22, 0x201847, 0x2811a7, 0x3008a7, 0x299561cc6615c2288d0205862, 0x403947, 0x48016b]⟩,
  ⟨3606382, #[0x69a321cc0708d028880e15862, 0x1761cc630080e80d0218856, 0xe28cb00d028889a05856, 0x10e2c474887218a22, 0x40711d221c85632a22, 0x201847, 0x2810eb, 0x3008a7, 0x380113, 0x16a549165dc068886203d0308856, 0x484143]⟩,
  ⟨3607355, #[0x22674a4a5d8221bd0308806, 0x24a4bc02898221bc6201d02, 0x80467, 0x8c92f018c308a221b82340816, 0x181107, 0x4225daea4a89a3080288d02, 0xba92b08a223082205d02, 0x188928c222c6205d02, 0x12a88c623082205d02, 0x40384b, 0x483037, 0x50292f, 0x12f018225dc221ba2201d02, 0x2ef188c3008221b81740a22, 0x686107, 0x705923, 0x78218f]⟩,
  ⟨3607447, #[0x2321b85a2c9e340c220182e, 0x1e20c8b318866bb8034082e, 0x800af, 0x708d208c02bb9271880b4082e, 0x181097, 0x2ea0daef4084e0182e, 0x9118c460184f4882e, 0x30289b, 0xbbc0219c6213d022a82e, 0x403833, 0x2ee189e30880301d022a82e, 0x504a4b, 0x1b88a19c0318a22bb8034082e, 0x6059c3, 0x682227]⟩,
  ⟨3607451, #[0x8c92f01d0288c221b802, 0x8884e74a6e0cd2308806, 0x802eb, 0x2322684f1886f40c0288806, 0x18108b, 0x4b9d21b82319c228882f40806, 0x282113, 0x4bc63008274082e88806, 0x42301d020992e3a806, 0x18900aeb4082e26806, 0x4840e3, 0x503927, 0x12e74c668882e09c2340806, 0x60592b, 0x28684b, 0x70318f]⟩,
  ⟨3607453, #[0x88aef01d030884e3480a, 0x4b8b29bd2216c223480a, 0x802eb, 0x23226c6288d030084e028d2, 0x18108b, 0x2c89b19a223484e02c220bd02, 0x282113, 0x9b18c0202d02888d21382e, 0x108c0626d023a84e3480a, 0x2eebac467c8821382e, 0x624621689b4082e, 0xbbc6220d021382e, 0x5850c7, 0x604837, 0x6840e3, 0x703927, 0x228d300c6288aee0b85a02d02, 0x8079c3, 0x8830af]⟩,
  ⟨3607867, #[0x5ac06a086e26c2230d0292802, 0x8c906a092f018061b82308d02, 0x800ef, 0x101c234089a898c292802, 0x403718a2608d02, 0x101c228980740822, 0x282067, 0x8442244d2200a4a, 0x8980748c2208a4a, 0x403867, 0x4832eb, 0x501873, 0x10087241c6201a2608d02, 0x4024bc623096608d02, 0x444659c6208d22, 0x101c225982b48822, 0x787067, 0x806873, 0x88616b, 0x9058ef, 0x74c66898c226c22928021bd02, 0xa09923, 0xa810eb]⟩,
  ⟨3607965, #[0xab91279aef18a8220c460284e, 0x402bb89718a83408d21380a, 0xbb9f244c6311882a084e, 0x16c062892f40a82, 0x8408216a8318aee, 0x2019f3, 0x2e2084a8992f18d02, 0x302a33, 0x381037, 0x4008e3, 0x480127, 0x55a260bc667988203c2213d02, 0x40279a262884a26c6203d02, 0xa20da26bb9e61380f40c62, 0x686157, 0x7058eb, 0x7850ef]⟩,
  ⟨3607993, #[0x2ee89c6279c46308260585a, 0x2aebb9e71884e3081711826, 0x8016b, 0x46655c22798c216d0226a26, 0x40318d027989a3884e, 0xa41e612d030089a, 0x1489e62684f088e2, 0x302923, 0x3822eb, 0xabc62bb9e613c4630826, 0x4840c7, 0x50196b, 0x5810eb, 0x41d2289957188163485b1189a, 0x928e31984b08a263480f4089a, 0x7068eb, 0x7861c3]⟩,
  ⟨3608119, #[0x4bc074880308a6ea890290862, 0x40201a6e08aa240c6348a42, 0x110058af08a4348822, 0x2a25a90208c2348a42, 0x181033, 0xaa29b90218d2290c22, 0x282067, 0x300aeb, 0x380073, 0x3629aee5a95618aa200c6340a42, 0x4841cf]⟩,
  ⟨3608123, #[0x2ef01aaf08aa29b8c290822, 0x100a6ea8c6230d2208a42, 0x1100598f08a4348822, 0x2a29bd2290c2230822, 0x181067, 0x200aeb, 0x280073, 0xba9574891708a6ea880690822, 0x383123, 0x12203c02bb96a30aa208c6340a42, 0x4840ef]⟩,
  ⟨3608221, #[0x28c02bbd03188969884e, 0x6502bba6213896, 0x45a6348c2213896, 0x100c47, 0x1169bc2220d2213a62, 0x2018d3, 0x2802eb, 0x12700c629b917488829884e, 0x3831e7, 0x10192708a6e45d222080e9884e, 0x48412b, 0x3492645c469889602d231884e, 0x38c0220926bba6203c634084e, 0x60592b, 0x685033]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part05Safe : Family 1 11 odd13Part05 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part06 : List Profile := [
  ⟨3610167, #[0x32ae2c22408625aa4348802, 0x18b8a9b9030880348a42, 0x440620ca6f0880290d22, 0x100c07, 0x180073, 0x1cc020aa629b88e4080318d22, 0x282267, 0x8496e9b862a2c624892b48802, 0x2838a7, 0x4031cf]⟩,
  ⟨3610171, #[0x210e2c22a298e3088f48802, 0x32a308265aaaf08c6690802, 0x80157, 0x1cc020aa629b8e223c6348802, 0x181267, 0x7281c02098c290a6e4ac6200d22, 0x2820ef]⟩,
  ⟨3610230, #[0x1cb8a40a6223a6f08d2201856, 0xaee280708d2290856, 0x98908ae01c2215d22, 0x100c07, 0x23b8aa2c225a80615d22, 0x201b2b, 0x7240a6eaba4201c2319856, 0x302957, 0x3801a7, 0x299a623956a2a6f1885748806, 0x1cc0240a6223a6e01c6348856, 0x504963, 0x5841cf]⟩,
  ⟨3611191, #[0x99c465bc62a2ae34890218802, 0x9986640ae31188f18a8a00d22, 0x800b3, 0x267019230888e01ae211d22, 0xba84f0888e0190348ae2, 0x2402a00c625b902b8d22, 0x282037, 0x301a07, 0x9982a0d92a4088e00a6f18d22, 0x4038b3, 0x48112f]⟩,
  ⟨3611195, #[0x1d29992311c62b888ea28c348802, 0x74aea48c2223976b88c200d02, 0x8b18c469282a38ae200d22, 0xac661dae2928e340802, 0x2402a38c625b802b8d22, 0x20188b, 0x281037, 0x300a07, 0x38012f]⟩,
  ⟨3611291, #[0xca8d225c020bc624994b48802, 0x101c222584e92d2252806, 0x9601d024984f1894a, 0xc226e3880249d22, 0x13a6e5280692d22, 0x201867, 0x2812eb, 0x300837, 0xd300a6e0b927188034894a, 0x403a67, 0x48012f, 0x10084f18a6e7a9260b88b48806, 0x26e74c6208a0649d2252806, 0x1d230a6f189268194a00d22, 0x686117, 0x705833, 0x78512b]⟩,
  ⟨3611703, #[0xb20daee92c62a090218d0200ae2, 0xa8361d802a090223c66b8d02, 0x28200ae248c6223d02, 0x308a08022396a48d02, 0x1812eb, 0x2380219a831890340ae2, 0x28202b, 0x2a2980248a8223c62b8d02, 0x3831cf, 0x400c03, 0x48012f]⟩,
  ⟨3611707, #[0x402bb92203a4b18a83408c2b8822, 0xa8361d802a08e223c66b8d02, 0x2823888e00ae318d02, 0x6416e3880348ae2, 0x5b8e2a08034096a, 0x201aa3, 0x2812eb, 0x4888ea0c623080340ae2, 0x38302b, 0xe488c213a8223c62b8d02, 0x4840ef, 0x500c03, 0x58012f]⟩,
  ⟨3611833, #[0x101a8248d2308b2a3085a03896, 0x4e7a8c740c622580e, 0x1107a85b408c62580e, 0x100aeb, 0x488c27a85b408971880e, 0x201957, 0x1567a82e138c603c6340896, 0x302aa3, 0x3800f3, 0x100aee4984ea0c63408c203896, 0x3c9265d9ea168c3408971880e, 0x504957, 0x5841e7]⟩,
  ⟨3613111, #[0x46602b06a39c262d022585a, 0x22a0492311b67489c22585a, 0x80407, 0x4c025d9c219b662a8974085a, 0x1810d3, 0x1662d80adaa3216c464989a, 0x11181226b6a489c216a32, 0x28eda89a7092600a32, 0x11026d0200a8e49a32, 0x4038a7, 0x483103, 0x502c63, 0x1019c22a912048671189a16d22, 0x6058d3, 0x68202f]⟩,
  ⟨3614007, #[0x722982a4c816e286e8ca8e08d02, 0x120eb661b8220aa8e5daae, 0x112a9956599760a8224cd02, 0x100c03, 0x36711aae4882a0496608a32, 0xd99560a822a3aae8c812, 0x2a91aaea39228c822, 0xaba8e8c86608a46, 0x1022aea3a465a822, 0x403807, 0x483103, 0x502aa7, 0x5820a7, 0x60198b, 0x680407]⟩,
  ⟨3614055, #[0x38a5997708d025a86e18802, 0x16a26b8b0886e1ad0233816, 0x800a7, 0xa9a3208b8b0886a508ce05d02, 0x181163, 0x1cf11d225a86ed986a18816, 0x16711976ab9560a86a00b66, 0x302857, 0x177119425ab6633aae0086a, 0x8406a18c22ab8028c942, 0x15a321886a05942abc22, 0x504a2b, 0x5842a7, 0x603963, 0x682407]⟩,
  ⟨3614903, #[0x2a009224cb06ba8a65da8f40896, 0x12e169265dc622a9f20e896, 0x10b285a49b662ad220e896, 0x100c07, 0x482e19c66169f2d98aa0e896, 0x20182b, 0x280403]⟩,
  ⟨3615127, #[0x402c1a2649c6218d220283a1682e, 0x28e2586748c620283a1682e, 0x36348961683a02c634882e, 0x10092f, 0x22626d23188660285a0e82e, 0x718668c85a02c634082e, 0xc22321398b4080a, 0x19a328a84e2ad02, 0x3830d3, 0x1f21982e0285a0ea32, 0x4841c7, 0x502c07, 0x58212f, 0x601c03, 0x6801e3]⟩,
  ⟨3615155, #[0x4ba328ac6292a8e0880740902, 0x2b08a2600902bad02, 0x4446289d0200922, 0x13c628980648d02, 0x1810d3, 0x200c03, 0xd8160aa261b82318d02, 0x302a2b, 0x4226289a0a80240aea89d02, 0x403aef, 0x480127, 0x40262a32c193259aea4080740822, 0x5851c3]⟩,
  ⟨3615799, #[0x13273aa601d0319902a3822, 0x199031882340a46, 0xa40664082291d02, 0x100aeb, 0x7201c6640a4608d02, 0x201b67, 0xd99222980719a4608d02, 0x3029cf, 0x380403, 0x71883a089029196aa3d22, 0xe2006a3822919025ad22, 0x18220e90291a8e5ad22, 0x5850b3, 0x604c07, 0x68412f, 0x724caa2738071996aa390208d02, 0x7872cb]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part06Safe : Family 1 11 odd13Part06 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part07 : List Profile := [
  ⟨3615803, #[0xd986603a4638d031996aa3822, 0x488c31882340a46, 0xa415630a4740822, 0x100aeb, 0x1561cc6630a4740822, 0x201b67, 0x4880ed9c6630a4740822, 0x3028ef, 0x9119a47408e20096a, 0x18402b, 0x38c2488231896b40a46, 0x5048ef, 0x58392f, 0x600403, 0x4b66a88ee48c66a3d0230822, 0x92866a8a8e0e8e318d225a822, 0x78712f, 0x806acb]⟩,
  ⟨3616023, #[0xbb9ce2dc22a0d020886e01912, 0x9298b088b60e807488221b912, 0x80073, 0xbb9c62d98a558624c80340912, 0x24a7180662c620886e44d02, 0x14086e449321984e, 0x6613a274086e, 0x8c9561984e, 0x6423200956, 0x403863, 0x48336b, 0x502813, 0x62a0d021395644932, 0x605aa3, 0x7398a189321b84e8cd02, 0x7068b3, 0x782407, 0x801aa7, 0x881403]⟩,
  ⟨3616051, #[0xd99ce5ac66a3a474090208806, 0x9291201a8f1986f40822, 0x6f198668993208d02, 0x10558668993340822, 0x1812eb, 0x200c03, 0x24a41a271180718d221b822, 0x3029d3, 0x380073, 0x12e62a4673a32a38071890340822, 0x48422b]⟩,
  ⟨3617847, #[0x738731880740a8e40b0208976, 0x2b19922a287605d0208b02, 0x140876c0a8a0a90208976, 0x2b40976c087648822, 0x1982240b025dd02, 0x10219b0208976, 0x3885a9225d822, 0x302807, 0x38236b, 0x4018a7, 0x481073, 0x500b8b, 0x580403, 0x131886608b02a397740902, 0x2b1883a08816a3922c0d22, 0x7069cf, 0x322918a62da8e05d2248822, 0x2982205d02c092319a8e, 0x58a6c0822e292348a8e, 0x908b2b, 0x98802b, 0xa07b67, 0xa8616f]⟩,
  ⟨3617851, #[0xe19c6238d02a397608b02, 0xee19d02058e2a3b0319822, 0x80367, 0x46340816a28c25a822, 0x30976c0c6340822, 0x640c25dd02c0822, 0x282407, 0x301aa7, 0xaa8a38b0318d025d822, 0x403957, 0xe3882aa2c625dd02c0822, 0x5048ef, 0x581403, 0x48ee19c6238b02a3d0208976, 0x16a48a4740b8aa38c25d822, 0x2461c96a05d02a3823198e2, 0x787007, 0x806b67, 0x88616f]⟩,
  ⟨3617902, #[0xa988e33c6311b221194348816, 0xce1a9425ac631184348816, 0x6a1d8426b942c0c6605d02, 0x100aa7, 0x1800ef, 0x4662394233b6740b2211816, 0x23b02118cf1894340816, 0x246c884633d0250816, 0x6406b408425a816, 0x23b221194340816, 0x484157, 0x503863, 0x583407, 0x602aa7, 0x7633873408165a842, 0x462588ce10816c0d02, 0x7872a7, 0x29943188423381740b02, 0x8880e7, 0x6a1d94233842c0c6605d02, 0x98916f, 0xa068ef, 0xa82403]⟩,
  ⟨3617910, #[0xb71187633b034884205902, 0x3221d863199ae4085740816, 0x80073, 0x466a996a338774090210816, 0x5896a339031885605d02, 0x118488765ad0205842, 0x16a339021081740876, 0x302867, 0x382407, 0x401873, 0x481403, 0x132a99622d806c89ae4084340976, 0x58516f]⟩,
  ⟨3618871, #[0x12f1881219a8e0eac208b2240d22, 0x4c97629aeaa2806b882340922, 0x1822ba9761d922b8d02, 0x2c20a82348876c8922, 0x199760890340b22, 0xe20620092348ae2, 0x282017, 0x3018a7, 0x381407, 0x120a822ba8765d922b8d02, 0x48416f, 0x50092f, 0x580403]⟩,
  ⟨3618875, #[0x12e0486718a8eb083ac88e208d22, 0x2a098031883b48ae2, 0x240763880348ae2, 0x198021d82748ae2, 0x1810c3, 0x200c07, 0x198e25d822ba876b8d02, 0x302acb, 0x1d2a2866058e318822c8d02, 0x403aef, 0x4a8a19ac21dc6638822c8d02, 0x50496f, 0x580403]⟩,
  ⟨3618971, #[0x402d9aea4983a1394a0b80625d22, 0x928663c803188965282e0ed22, 0x7c8961984e0b94b1983a, 0x210c882e5280348876, 0x4eb286652876c8d22, 0x2018d3, 0x281407, 0x1d20182e4cd022594a13c66, 0x38324b, 0x400c03, 0x480307]⟩,
  ⟨3618995, #[0xb28367ac620e85b4890201896, 0x212198020bc6252d220e896, 0x82067188034883a25902, 0x1984e0bd2225c625283a, 0x1812cb, 0x200c03, 0x280307, 0x12e4cac219a8e00aea0e89748902, 0x38316f]⟩,
  ⟨3619001, #[0x3c9eb189234883a3085a05896, 0x363094a16d22258171883a, 0xc2528974884f1883a, 0x103194a2585b4883a, 0x181407, 0x3194b488960584f1883a, 0x2822cb, 0x300c03, 0x380307, 0x4b83652c623085a0e89748816, 0x928363094a2581613c634883a, 0x504b07, 0x58416f]⟩,
  ⟨3717483, #[0x3228a9ae1d86e2686b3082a00d22, 0xf233cc21b86b48802, 0x308398ce1acc348802, 0x100837, 0x142c98ce26a2e00d22, 0x110508d626cc200d22, 0x2820f3, 0x30188f, 0x1423cb4a268ce0096f30d22, 0x403b23, 0x50a2a3c89ad28cf3086a00d22, 0x504ac7, 0x580163]⟩,
  ⟨3726427, #[0x6a956a18761cb0a30d2330822, 0x6a8255876c28c21ccc348822, 0x802c7, 0x24e1c8e201876c293730822, 0x8224e1c8c21dd2208cc2, 0x6a8e2018721dd2208cc2, 0x2820e7, 0x3018f3, 0xa8a4e1c826309361d802eacc2, 0x403ac7, 0x48120b]⟩,
  ⟨3729755, #[0x1b26a92e09836d2802309d28bd22, 0x13609b62748c2eaa2eb3802, 0x3674a2f48b6238802, 0x2080dd23308e274802, 0x18112f, 0x26836388d600cc3489d2, 0x2820cf, 0x3008eb, 0x920db624c8e2748028bd22, 0x266a9ae309d200acf48a2e, 0x484067, 0x5038f7, 0x580227]⟩,
  ⟨3730523, #[0xa981a558eeb383608cc230d22, 0x4b81a919563b83630ace08d22, 0x800f7, 0x1aea98663bacf308e348802, 0x55802c2ace3b8c330d22, 0xc25220d8e330802, 0x100dd2274822, 0x363b8e348802, 0x3830e7, 0x40283b, 0x156198ee08d2330b0a, 0x5048cf, 0x582283, 0x60192f, 0xe8866c28ee38ace00d22, 0x82036b3803489d2, 0xdace3bd2238802, 0x8078e7, 0x156008c2c28eeb3d22, 0x9088cf, 0x98712f, 0x4b9aa0d8c274ace08d22, 0x1a80ed89560d822b3d22, 0xb0a8e7, 0xb8a247, 0xc068f7, 0xc81287]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part07Safe : Family 1 11 odd13Part07 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part08 : List Profile := [
  ⟨3730715, #[0x1c6b9b623a87a018224c8e330baa, 0xa38064cb4238cc348822, 0x6407aea8e330802, 0x148956a3803308d6, 0x181067, 0x136138d6eacc24c956, 0x282247, 0x300a0b, 0x136d0a2a138c204826eacc2, 0x403aa3, 0x1ba2a048ee0daaa30cc208d22, 0x5049c7, 0x5802a7]⟩,
  ⟨3730763, #[0xee2695633cc21ebaa0086a, 0x3aa8b87a008d6, 0x89488028b8ce, 0x1009af, 0xea87a55803308d6, 0x20186f, 0x3aa1ecc21a8ce55802, 0x302a47, 0x71836558d68b86a00d22, 0x40383b, 0x4802a7, 0x30a1c80eaacc233d220886a, 0xe6aa8362680233cc34886a, 0x60586f, 0x685343, 0x22674ace26836358e7308021ad22, 0x7872a3]⟩,
  ⟨3741415, #[0xb9e67a85a5581a1dd2330862, 0x119620686348b8a, 0x4602206877308d2, 0x100ce3, 0x2206962e29eb488d2, 0x201bc7, 0x169ea55cc229d2206862, 0x302943, 0x1ea2b8021d9767c95730862, 0x403a67, 0x480187, 0x79956169ea1da120686330d22, 0xc21627ad221880284cc2, 0x60296b, 0x386947, 0x705987, 0x7851a7]⟩,
  ⟨3769271, #[0x4e2889c2e289a2b976f8802, 0x5d9368b9e2268022bbe2, 0x3c62b9e28bbe208816, 0x241e28bb4a05be2, 0x78816d2a2e08be2, 0x20185b, 0x281117, 0x300c27, 0x3800a7, 0x18966f19e216d222b81730be2, 0x4840d3, 0xa60c8662693678802d297730be2, 0x58506f]⟩,
  ⟨3773111, #[0x2392a7ad2330a122b802, 0x2b92a84cc22e802, 0xa20ba00cc2d2a12, 0x10088b, 0x12a2b9ea008bb30a12, 0x201bc3, 0x280427, 0x426f08aa4a8ae2e80330a12, 0x383033, 0x224dbc24a806e2a122ea6e, 0x3c2228aa008d2d2a13308ba, 0x504c27, 0x584067, 0x1164982a229f22ab4a5d802f8cc2, 0x686267]⟩,
  ⟨3775031, #[0x2bbc62ebe2b09021893600cc2, 0x10218bc6b8b264d8ba00cc2, 0x62f1ac2408022e8364dcc2, 0x100a67, 0x1800b3, 0x3c6f88ba40862b8cc24d802, 0x9130be2b8d2240802, 0x2e2849362380330902, 0x38324b, 0x88bb30be24d806b8902, 0x484067, 0x50292f, 0x3c622ae2849224dcc22e802, 0x22f1a1240ae24dcc22e806, 0x686067, 0x7058b3, 0x782207]⟩,
  ⟨3777461, #[0x4c8aae2d220589af882a9b846, 0x1308af488162682a11a8e, 0x22f4882a05b4aa3846, 0xe28af4882af8846, 0xc730b4aa3846, 0x29034a6e11be2, 0x28238b, 0x3019f3, 0x38118b, 0x400b07, 0x22ae280a9b84748a8e2682a, 0x50494f, 0x580127, 0x1265982e02b4a0acc34889a16be2, 0x68612b]⟩,
  ⟨3778875, #[0x4dcc204b4a5dbe2138e2, 0x2ea3881213b4b48be2, 0x903884e04be2d2cc2, 0x100937, 0x1800eb, 0x1609be292a2e4184f48b4a, 0x282167, 0x12f38b4a04aea0d8225d906, 0x9ad283a04a8eba84e38976, 0x403923, 0x4833c3, 0x4d9060482b30b4af886e5d822, 0x24a0e82a38a8ed2a2e08976, 0x2ac181638a4a08cc2a3d22, 0x686367, 0x705bc3, 0x785067]⟩,
  ⟨3780845, #[0x307489af3096223846, 0x211489eae29621188e, 0x800f3, 0xd9d226b9633081a23846, 0x181323, 0x3c2c09af4880b3096223846, 0x2820e7, 0x7ab0309882f880a58cc22e846, 0x38302b, 0x1b2d9d226b8b65881a23846, 0x2ad99af3088f489621181a, 0x5048d3, 0xc18aa20c262e81a58be330846, 0x6058e7, 0x6842c7]⟩,
  ⟨3781301, #[0x132f89eb4881730846228c6, 0x2082ec2605be33088a31846, 0x80307, 0x4db66f89760acc22280a, 0x4db6730be25d8c60288a, 0x201927, 0x126029763488b09846f8cc2, 0x302917, 0x381033, 0x126c1936d282a5d80a22be211cc2, 0x484323]⟩,
  ⟨3782711, #[0x1dac6f0a8eb8d2201cc240822, 0xa6b897601bc24dcc208922, 0x1cc25dae24d8222c922, 0x11005936d2cc208922, 0x17619936b882330902, 0x20182b, 0x2810a7, 0x30092f, 0x380213, 0xd98a6f88064d822b892330976, 0x3c22e8a60593608ae330922, 0x6f08365d82240936b8cc2, 0x58502b, 0x604933, 0x68424b]⟩,
  ⟨3782715, #[0xd9836748064d8e2b88225dcc2, 0x6609802ba9d348ae2, 0x2901982674802b8cc2, 0x100c27, 0xa922089365d9d2b8cc2, 0x201ac7, 0x164b8c248ae2089d330d22, 0x302b67, 0x380327, 0x1324b9d2018364dae2388225dcc2, 0x48424b]⟩,
  ⟨3788059, #[0xb992e71ace09a2e00baa3d8c2, 0x4d95682ace03a2e088c2ea8f6, 0x80073, 0x7aaaaeaa08263dbaa30802, 0xd8c28b82748a263d802, 0x188baaaa38baa008f6, 0x22e09a26308023dbaa, 0x302867, 0x38207b, 0x4018eb, 0x30a3aaeaaad22088f63880e, 0x1568ba0a038f6b3baa30822, 0x585067, 0x6049c7, 0x681383]⟩,
  ⟨3790903, #[0x4db821d8362eae20880640cc2, 0xb396ee0ae2298034886330922, 0x803e3, 0x2cb8223d220190330ae2, 0x2412e1dae22e80640cc2, 0x201c27, 0x2a23b822980348922b8cc2, 0x302853, 0x2c64b8b223d22b880640cc2, 0x2c618ba2008a748922b8cc2, 0x484053, 0x503acf, 0x581213]⟩,
  ⟨3790907, #[0x136e082730baa30876b8802, 0x136b887648802ea88e30cc2, 0x802c7, 0x8ee09d33086638ae200d22, 0x8ee09d200ae2198e330d22, 0x201acf, 0x2813e3, 0x8ee0866748e200cc348ae2, 0x46066e0802b887609cc2, 0x1988ee080238876b8cc2, 0x48416f, 0x503937, 0x2c64b88eb89d330803488e2, 0x20602b, 0x685acf, 0x7030f3]⟩,
  ⟨3791399, #[0x1e9ca0d862f18ba00cc2, 0x4e22eba27282a00972, 0x844262e91618972, 0x1489165b9720082a, 0x181023, 0x2008a7, 0x2803e3, 0x423a27280348cc20c862, 0x283a4b, 0x403327, 0xa18361e9ca458322ecc218802, 0x504ae7, 0xb2b08ba458020dce218972, 0x306207, 0xb3a867287a0d8ba4580218cc2, 0x706ae7, 0x785a67]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part08Safe : Family 1 11 odd13Part08 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part09 : List Profile := [
  ⟨3812589, #[0xa89ae11c07489922081a, 0x388a9a82118374881a, 0x2a61682e20d220d81a, 0x1008cf, 0x1800b7, 0x1ae648473881a, 0x1ae0b9921681a, 0x302aaf, 0x5c61a833881a, 0x192119af3881a, 0x48402f, 0x5039ab, 0x1ab0199211a834881a, 0x605cc3, 0x52301992a085a2081a, 0xf1186a088206ce2, 0x102282648821681a, 0x807aaf, 0x8870b7, 0x9068a3, 0x9821e7, 0x1aaa8846649af01d222081a, 0x2e55aa6169af30d222081a, 0xb0a943, 0xb8a0e7, 0x55aa66bcc216d2206882, 0x4c22c8566bd2206882, 0x13095615d2206882, 0x524c21581b48882, 0xe0d8b3, 0xe8d0ab, 0xf0c8ef, 0xb0f8a7, 0xb90163, 0x108c1a3]⟩,
  ⟨3812667, #[0x8acc24489aaba8e4c802, 0x4c2a8822ab8364c912, 0x4452204836, 0x483701aae, 0x1814c3, 0x406aba4608a8e, 0x28204b, 0x88364c91301aae, 0x383233, 0x400a83, 0x480073, 0x16aa9c668a8c338a8e4c822, 0x585067, 0x3aa635a2a0dcc244d2208932, 0x686167, 0x5a86e8a8c226c6738802a3932, 0x3b9564b80644aa330d2208932, 0x807967, 0x887123]⟩,
  ⟨3812715, #[0x467389128a8022682a, 0x4673882a1a89a00a2a, 0x80247, 0x2333889a8a86a35802, 0x4c34889a8a82a1a802, 0x20196b, 0x28106f, 0x6e8acc20a89b489ae1a802, 0x383227, 0x4c28a80226d221a82a, 0x8a86a06ce22682a, 0xa2b3886a2682a, 0x585057, 0x604a33, 0x46626ce20aa2a0086a, 0xb24c3488021a826, 0x13089b488020a86a, 0x80796b, 0x8871d3, 0x90686f, 0x9830ef, 0xa04167, 0x11983738a2a0089a0a86a, 0x11981a8ace21a8220d82a, 0xb8b2a7, 0x1948c066b86a0a89a, 0x5230189a6b82a0086a, 0xd0c857, 0x130a2a6bd222682a0086a, 0xe0daa3, 0xe8c227, 0x28b143, 0x1428a9ae26cc20ad220086a, 0x100fa27, 0x108f06f, 0x110a963]⟩,
  ⟨3812813, #[0x1aa39c6628a2a1589b3881a, 0x119a2a398a226ce21581a, 0x10189a398a33885606836, 0x1008eb, 0x180187, 0x290558b6268a20683615ce2, 0x649e3018566b88206ce2, 0x78c66558362085606ce2, 0x3830ab, 0x4029ab, 0x482283, 0x23242a2a2085602ce2, 0x398828a81a15ce2, 0x2881a269e28ace2, 0x6861e7, 0x7058b7, 0xb24c34885602882, 0x26ce21582f1980a, 0x888113, 0x9058b3, 0x9879a3, 0xa000ef, 0x20a983, 0xb051c7]⟩,
  ⟨3815787, #[0xc8a8a0d8273086a0aa2b48802, 0x101836b0d22268d6, 0x3083a82a26d22, 0xea0ac074889a, 0x1814c3, 0x2009af, 0x406268f235d22b0802, 0x30284b, 0x268f235ce20086ab0c66, 0x40396f, 0x9b308e6b09ae3586b48802, 0x504943, 0x5802e3, 0x3221ba2a0d86b308762682a00d22, 0x686167]⟩,
  ⟨3827003, #[0x4c214a2aea87a26812, 0x290e98ea04b0a1e822, 0x802a7, 0x5c822d8aceea87a38812, 0x18106f, 0x246d089aa387b308e200ace, 0x282347, 0x1565c8f61e89aea8c200ace, 0x4661b96aa3ce23089a00ace, 0x403b43, 0x483067, 0x12291966d18c330802ea89a1eace, 0x5850ef]⟩,
  ⟨3827051, #[0x4e2e9baa0aace2686a, 0xabba6c28ea1a82a, 0x244e20abaab386a, 0x100973, 0x1802a7, 0x138ba6ea89a0a802b386a, 0x282057, 0x17255ce22682aea802b386a, 0x38306f, 0xe9b0b3881a1a8ceb389a, 0xe99af388020aace2686a, 0x504857, 0x17250baa0ace20089a1aace, 0x60586f, 0x684343, 0x1b8ef3889ae982a0086aeaace, 0x1b962e986b3880226baa0aace, 0x807b43, 0x887167]⟩,
  ⟨3830123, #[0xd189b308f3488d65086a00ace, 0x1e94226c66c286ab38d6, 0x10930d22c288eb38d6, 0x1721ab0b48826b38d6, 0x1810e7, 0x200a8b, 0x9b38942c2c661a802b38d6, 0x302853, 0x380303, 0x3023d9423c89ae990748ace35802, 0x484167]⟩,
  ⟨3830839, #[0x16e73872c0cc2a38224080748ace, 0x2a6a39221883a00b4748ace, 0x208d1bab3880248ace, 0xa6eab460092338ace, 0x1811cf, 0x2982248b0201bab38ace, 0x28202b, 0x300b63, 0x1c96a23ce200baa40ace, 0x5b82201b2240ce2eaace, 0x48402b, 0x1841890200a8ecab4748ace, 0x5851cf, 0x603a47, 0x6800b7]⟩,
  ⟨3830843, #[0x3cb2ae992230b0203d2208ace, 0x46603b2248ce230b0a08ace, 0x3ba648aae30822c2ace, 0x6200e558c2abc6608ace, 0x1810f3, 0x20096b, 0x280363, 0xf6a2ba603aae5a92230baa08ace, 0x383247]⟩,
  ⟨3830875, #[0xa28f33080ed18e219d2208ace, 0x7a6bb020e8e31986608ace, 0x441ae09aae19cc200ace, 0x1489ae19b223882330ace, 0x181347, 0x20080f, 0x280363, 0xf603b22a28e2e987a19baab3822, 0x383247]⟩,
  ⟨3830891, #[0xeec087338ba600baa09ace, 0x3a1caae09baae982a00ace, 0x8016b, 0x3a658b0200bab388ce09ace, 0x2ae58b0ae98220aace, 0x8abba60aace, 0x2aee98020aace, 0x302853, 0x588234882ae9ace, 0x40383b, 0x4821af, 0x58ba600aae33b0a09ace, 0x5850e7, 0x60196b, 0x68128b, 0xa2b4730aae0abaa5086a00ace, 0xc89ae0a826e987200d221aace, 0x80783b, 0x887247]⟩,
  ⟨3830899, #[0xd8b4658ce2c2c660190208ace, 0x3a658b02eace20182240ace, 0x58aaec2ba60190208ace, 0x6203aab8071982240ace, 0x1811af, 0x20096b, 0x28028b, 0xd19ce1e8733080640baab3822, 0x162e9b2338806ea90208ace, 0x7a04866c8cc2ea82240ace, 0x48416f, 0x503a8b, 0x583247]⟩,
  ⟨3867575, #[0xd248b8a59c2678a6e5d89a00c02, 0x19b8b099c29b97626a2300802, 0xe29767c8af0089a78802, 0x5b30816499f226c02, 0x11016cc226c2205926, 0x201c27, 0x281113, 0xae0abc67ccc20582300a22, 0x3830d7, 0x4008a7, 0x480103]⟩,
  ⟨3868391, #[0xab9a69b96319bc69080300862, 0x38a9b9a2f1d2200c0290862, 0x841ce45a4206c6708862, 0x1c9a29b80319c2218a42, 0x181047, 0x2009f3, 0x28002f, 0x2ae79872558a600a6319a6f08862, 0x383147]⟩,
  ⟨3868471, #[0x5ac0645977388630886e00a22, 0x640173882280c02, 0x101ce30881680822, 0x100c67, 0x38a98ce21c80280c02, 0x201bc7, 0x1cd230086f3081608a02, 0x302833, 0x9a0ac26009761bc0330a22, 0x4038d7, 0x4800af, 0xa68c87218a621bc068080338c22, 0x5851cf]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part09Safe : Family 1 11 odd13Part09 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part10 : List Profile := [
  ⟨3868475, #[0x38a5abc7388c205c0288822, 0x466f192a9880738a0300822, 0x800ef, 0x244c348c0200a02, 0x10181738c2280822, 0x201977, 0x262e2ce20091680c02, 0x302bc7, 0x119ce20a81645c0288822, 0x403867, 0x3c630a624ad2208cc280c02, 0x5048ef, 0x58118f, 0xee8c8c30186e26a6338a0308802, 0x686123]⟩,
  ⟨3868519, #[0x466f196205ce30085688862, 0x162f186e5dce200a2300862, 0x8038b, 0x29bc650d2215cc300a2218816, 0x181113, 0x4673885605c021a862, 0x1308034886300a22, 0x194886a18c02, 0x634880288c02, 0x403847, 0x48338b, 0x5029a7, 0x11986205a2215ce21cc02, 0x605bc7, 0x3c688d220596215cc218c02, 0x7069cf, 0x69bc65886e888034886300cc2, 0x807833, 0x88216b]⟩,
  ⟨3868526, #[0xef48a6e55c220586288856, 0xe74886330bc700a2203856, 0x8016b, 0x3b8e618c66f1a233881700856, 0x181113, 0x8635c66f1ce300a2215816, 0x2187338c6632c0215a22, 0x11308634884a88c02, 0x63309434885708a22, 0x4038e7, 0x483117, 0x5028eb, 0x581963, 0x6020af]⟩,
  ⟨3869499, #[0x5dbc738a220ac020086e, 0xf1ce25d82300a220186e, 0x8008b, 0x8a88bc63586e5d80338c02, 0x1812eb, 0x2ea3089b389770086e88802, 0x23230c0738a221b81608c22, 0x30292f, 0x382107, 0xa44060dce280816, 0x101ce308a2205822, 0x50484b, 0x2ea0881688c0245ce2, 0x605bc7, 0x89168892abac2338816, 0x7069d3, 0x3c71992a30c0208ce288816, 0x807867, 0x2af1c6608c021bce288816, 0x3c7198c208ce21bc0205a22, 0x989107, 0xa08923, 0xa8418f]⟩,
  ⟨3869591, #[0x4c300bc74886e229260082e, 0x12b01a6f4892608c220282e, 0x8012f, 0x308788ab3089b488360082e, 0x12a2ac033089b489260082e, 0x2019c3, 0x281227, 0x2bbc618ce2788ab198030082e, 0x348b22a89a49d2308cc20082e, 0x4039c3, 0x4830d7]⟩,
  ⟨3869595, #[0x12f38c663482e09c0288802, 0x3c6348269b82e88d2200c02, 0x802eb, 0x1d213c660b82688ce308806, 0x4ef182688a6e0b80748c02, 0x201aeb, 0x28112b, 0x612f30c0348a220982e, 0x26ce30086e0bc6600a22, 0x40385b, 0xf1c021bce31982e88802, 0x2286ef1c028882f38802, 0x5852eb, 0x6049c3, 0x708d209bc730d2300a220082e, 0x706867, 0x78318f]⟩,
  ⟨3869597, #[0x3c69bc667cc02888820b84e, 0x4ad22f1cc3008820ba22, 0x34a3226ce28882f0085a, 0x100aeb, 0x1801c3, 0x2c89a88d220b8d330c221380a, 0x282033, 0x4667cc021389a8882e, 0x19100c667c84e2682e, 0x403927, 0x269f300a220b84f1980a, 0x504833, 0x4024acc28889b4884a0282e, 0x6059c3, 0x22bc634a233084f4880b0082e, 0x7068c7, 0x7830af]⟩,
  ⟨3870011, #[0x1d244a824bc66928061bce308822, 0x6246626ce30091292802, 0x119ce226c228986e92802, 0x100923, 0x4663089b38c2289a4a1b802, 0x201867, 0x41c02f1c6601a2738822, 0x12f00d23308c259822, 0x416730c2348822, 0x1309674882b08822, 0x484067, 0x503873, 0x58316b, 0x1120a9671989a00c221bce2, 0x686123, 0x7028ef, 0x7800eb]⟩,
  ⟨3870109, #[0x2ae79cc28c82f0880a2684e, 0x2320b80b309e70884e, 0x52209cc308a267984e, 0x1008eb, 0x2402e7980a13cc28cc22, 0x201aaf, 0x280193, 0x3c68c9e6a088202c033084e, 0xa2a09e62680a8c84f30c22, 0x403aaf, 0x4830c7, 0xf19e644cc2a0c022084e, 0x8ca83008a3309e62680e, 0x6059c3, 0x156798820bc228ccc21380e, 0x7068ab, 0xa0d22799133084e03c22, 0x7982f30c2203a320984e, 0x8880ab, 0x1560ba327980f3088213c22, 0x9890c7, 0xa07993, 0xa850ef]⟩,
  ⟨3870137, #[0x3c630a267984e05c0330826, 0x12e30a267985a05cc209c22, 0x802af, 0x74a2630d22139e605c2330826, 0x1810ef, 0x52330c228984e099e6, 0x12e89cc216c22099e6, 0x302aaf, 0x52330c22899e613826, 0x130a26139e609c22, 0x2261682730c22, 0x1009a3216c22, 0x585407, 0x604927, 0x6842af, 0x703993, 0xf18c213c0330a2679826, 0x4b8c216a27309e609c22, 0x8882af, 0x9078c7, 0x558c212d23089e73080e8989a, 0xa099c3, 0xa820eb]⟩,
  ⟨3870263, #[0x4bc074880308a6ea890290862, 0x65acc208d22a890308a42, 0x1488ae08aa300a4a, 0x2226f4880300a42, 0x181263, 0x2a25a90208ce308a42, 0x282033, 0xaa34890218a429bc22, 0x383067, 0x400aeb, 0x480073, 0x4bc0608aa240d229b80708a42, 0x620096a4a90338c6690c22, 0x6008b3, 0x685873, 0x7051cf]⟩,
  ⟨3870267, #[0x2eaf1d22a8a6f008c290822, 0x9bd2301aa230c2208a42, 0x14898ea8c0208a4a, 0x2226f48c0200a42, 0x181263, 0x2a348a429b8c208c02, 0x282067, 0x300aeb, 0x380073, 0xba9574891708a6ea880690822, 0x484123, 0x725580e5a8c2a8c231982338a42, 0x5850ef]⟩,
  ⟨3870365, #[0x1f2f1c660bc0290a6e13882, 0xbad2300a6e9082e2084e, 0x9079c660bc229b84e, 0x2420bc6620c229b84e, 0x1810c7, 0x2009f3, 0x280193, 0x49c0645c2348a6e03a622084e, 0x38312b, 0x156499f2458829880f08a6f1984e, 0x484033]⟩,
  ⟨3872311, #[0x32ae2c23489021896a90802, 0x20701c229ba434886200902, 0x80267, 0x406999234880690a6e11c22, 0x18aae9b90200c6708a42, 0x440620cc229b80290d22, 0x282407, 0x301a07, 0x381073, 0xf1c0684a4218a6e4092b48802, 0x818622b9024aa4319c2200ce2, 0x504873, 0x5841cf]⟩,
  ⟨3872315, #[0x81b8a55a8b08a6f4888e30802, 0x4069982748a429b8c200c22, 0x8438b48c22638c290802, 0xaaae38a6f19c2200a42, 0x181157, 0x200a07, 0x280073, 0xf1c063ca4209a6e3092b48802, 0x81826638c24aa4319c2200ce2, 0x403873, 0x4830ef]⟩,
  ⟨3872359, #[0x7386b19ce29894206c2215862, 0x4c2739429081b0085748862, 0x28a29943308170085748862, 0x100a67, 0x1803c7, 0x4e229c2251a421586206c66, 0xa6cac02908321586206d22, 0x302c07, 0x13881a5086215c6690c22, 0x90857488622bc02, 0x1881ac2348862, 0x42338a420082a, 0x585023, 0x60496b, 0x2420c8569bd2218c22, 0x706947, 0x784407, 0xa65081b30c229086215d22, 0x8881cf, 0x903873, 0x9821a7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part10Safe : Family 1 11 odd13Part10 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part11 : List Profile := [
  ⟨3872371, #[0x1cb8a9ba634890223c2201856, 0x38a5ac22a29034888e01856, 0x26eab8671986b08856, 0x1ad229b86700856, 0x2606b0886748856, 0x20196b, 0x281407, 0x63ce24080719a4308856, 0x383157, 0x400873, 0x4801a7, 0x725a96e9890222c2201cc348856, 0x5851cf]⟩,
  ⟨3872374, #[0x1a629b8aa288e9bc2255d2215806, 0x1cb8a9ba6223d2240c2201856, 0x32a5ac22e290290d2201856, 0x18902ab81b19a4308856, 0x2215601a6e90c2348856, 0x201c07, 0x281073, 0x3009a7, 0x380163]⟩,
  ⟨3872483, #[0x5b9cf3891652c670881a088d2, 0xf1ce25894b1982f0081a088d2, 0x80187, 0x4029b88e1d916528d319802, 0x16e7394b08916088d206c66, 0x201aaf, 0x4e206c670096234822, 0x4660898f088d2, 0x9000c670882a, 0x40396b, 0x1199620881b088d2, 0x5049a3, 0x5832af, 0x13096206d224582234c02, 0x6863c7, 0x4e2589170094a06c6634822, 0x787033, 0x802987, 0x8811a7]⟩,
  ⟨3873335, #[0x99cc25bc22a2ae34890218802, 0x9986640ae33088f08a8a00d22, 0x800b3, 0x4c2489770088e01ae309846, 0x644c2849034888eb8802, 0xba84e23c234880640ae2, 0x282067, 0x301a07, 0x2661990223ae200cc348c22, 0x8a0a90200c2330a4ab8d22, 0x484207, 0x5038b3, 0x58112f]⟩,
  ⟨3873339, #[0x9992301c22a288eb88c348802, 0x1229988eb8cc230d2308802, 0x32238c33092a0d802a2d22, 0x100bc7, 0x1801d3, 0x74aea4888e5dae308ce230802, 0x644c23c88e38d22b8802, 0xba82a23c2238d2200ae2, 0x383067, 0x8a0a8e308cc292ae200d22, 0x4841d3, 0x502a07, 0x58212f]⟩,
  ⟨3873435, #[0xba8669b9ea93c220bd2209802, 0xf309c66b892652802, 0x18908a4e38a6f48802, 0x100aeb, 0x130d2208a4eb88f252806, 0x201867, 0x667c82e9bc2293c660094a, 0x302a67, 0x38012f, 0xbac22139267aa6e0b88b48806, 0x4061da6e49a0608d2252806, 0x36938c21da6e8194a00d22, 0x585117, 0x604833, 0x68412b]⟩,
  ⟨3873847, #[0x4e25da4aa2c2208806b8902, 0x4664888f3880708a8211ae2, 0x80073, 0x7386738a830888e00c6640ae2, 0x1810b3, 0x148a8200c2330ae223902, 0x2820d88f3890200ae2, 0x308a08022396b38922, 0x383213, 0x402c07, 0x8482b, 0x7386600d22a090223c22b8cc2, 0x5850b3, 0x60212f]⟩,
  ⟨3873851, #[0x156f180e9283730a83488c2b8822, 0x148a8223c2330ae2008e2, 0x28292837388e200ae2, 0x6416e38d2200ae2, 0x5b8e338a820096a, 0x201aa3, 0x2810f3, 0x300c07, 0x1231988f38c22a08c200ae2, 0x40382b, 0x3b86600d22a08e223c22b8cc2, 0x5049d3, 0x58012f]⟩,
  ⟨3873977, #[0x4e20dc667aae23080e, 0x3c719a820dce23080e, 0x802a3, 0x5d9eb30c22b880e3085a, 0x1812af, 0x282ca8c319ae3088261680e, 0x282157, 0x3748ae3308c21380e, 0x130c221680e30ae2, 0x4605a31cc2b880e, 0x4840f3, 0x503aaf, 0x11985b38836a096a3080e, 0x605aa3, 0xc2a0d2216ae209c233080e, 0x706957, 0x78312f, 0x64c233085b48a825a88e3080e, 0x156a0d22ca85b0880e238c2, 0x5b19a833896a23c223080e, 0x98912f, 0xa08923, 0xa881e7]⟩,
  ⟨3877179, #[0x206e13a2692ce2, 0x1b84e04c0738a26, 0x80467, 0x2ea4484f0086e04ce2, 0x181423, 0x41aea0dc261ba3213812, 0x282167, 0x1d209aea8c83613b0738812, 0x383367, 0x17689836c181338aea41822, 0x1322690738a8eba86e0584e, 0x504923, 0x58422b, 0x1d2d9aea449760aa8e04ce21b822, 0x686067]⟩,
  ⟨3877277, #[0x101a260dd22c183a0b8120985a, 0x1018ab08b074883a2082e16812, 0x800c7, 0x318b6269f20b83a16c228c80a, 0x6242226a2a8c85b3880a, 0x1089f20b89a0e85a02a32, 0x2821c7, 0x30670c2220a2a16ce28c80a, 0x3830a3, 0x401c07, 0x4811e3]⟩,
  ⟨3877305, #[0x1c20bb6701a3234a8f3885a04826, 0x46670ce3088d28985a05826, 0x101a8ed983a3485a8c826, 0xba83aa3c263484e8c826, 0x18112f, 0x2008eb, 0xd982a8ca8e0585b38826, 0x34c230184f38a2609816, 0x383467, 0x640338a3213826, 0xa3cc27c84e44826, 0x504c67, 0x466c1c024485b38826, 0x605b67, 0xc1c6630ce300a2613826, 0x7068c7, 0x7840eb, 0x802907, 0x880127]⟩,
  ⟨3881015, #[0x3665b83aba816a3ae219d2208902, 0xba97601a8f38822b8902, 0x1ce25d822ba922a3ae2, 0x1008b3, 0x2c806a39020897738b22, 0x2ab0823488b2c8922, 0x198224097738b22, 0x4601608ce2c8922, 0x383007, 0x4028a7, 0x482213, 0x5018b7, 0x928661d81608cc240a8f48ae2, 0x60596f, 0x68012f]⟩,
  ⟨3881019, #[0x130b0674a8e4881748b2230822, 0x76ba97738806a38e2b8822, 0x1199d2488c309b22b0822, 0x241d23880348ae2, 0x1389d23884e05b22, 0x201ac3, 0x2ea05ae2748e213c26, 0x302cc3, 0x381007, 0x4008f3, 0x48012f, 0x5baea05922b883aa38c208d22, 0x7199d238ac2a3822c8ce2, 0x660582238aeab883aa3d22, 0x68616f, 0x70592f, 0x785133]⟩,
  ⟨3881145, #[0x12708c067a83a3082613b2348816, 0x101932b8a8f488c20583a13826, 0xa382709ae213c66, 0x10882613c660eae2, 0x1814e3, 0xc213c66b8a8e0e826, 0x2820c7, 0x119c2674826b884e, 0x6402748ae27484e, 0x403aeb, 0x4663182674b2213c26, 0x5048d3, 0x583403, 0x28f198c20e82613c26c8816, 0x6862c3, 0x700927, 0x780307]⟩,
  ⟨3884347, #[0x8cc2605ba60a85241b0a268f6, 0x3ab4641aae00b0a268f6, 0x176c28ee5a802268f6, 0x1183bb0a5a802268f6, 0x1810eb, 0x200c27, 0x7a3bb46058c2c2852268f6, 0x302867, 0x38038b, 0x466abc02449660abc60586e088f6, 0x484123]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part11Safe : Family 1 11 odd13Part11 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part12 : List Profile := [
  ⟨3884395, #[0x232e98ef08ce21b8520582a2686a, 0x1597338c020582a2686a, 0x4085cb0a0589a1a82a, 0x4c2c28520589a0a86a, 0x18104b, 0x200c27, 0x38b38c021b8520a89a0586a, 0x302943, 0xeaf1ce2c281a5c8261a8d6, 0x4a1b8164489a5cc22358f6, 0x48407b, 0x503b47, 0x580163]⟩,
  ⟨3884843, #[0x2aeeaba63a86e4582a3d802, 0x138ba6eaa224586e0082a, 0x4261bbaa45802358f6, 0xcbaa4582a3d802, 0x640260082aea8f6, 0x20189b, 0x28107b, 0x300b8b, 0x380263, 0x5a8eb489723dc22458d61b802, 0x484347, 0x3bd223aa6ae98264582a008f6, 0xab872b390609ba69a82a3d802, 0x605a33, 0x685167]⟩,
  ⟨3884899, #[0x5c9629a976558d626ce20086a, 0x23309cc205a6a5086a088d6, 0x1cb48943088d605cc21a822, 0x100967, 0x180347, 0x4673886a35c0200872, 0x30930baa1c86a0082a, 0x302c27, 0x5c977388021a8d700872, 0x403acf, 0x2ae5dc0226cc25882a1a802, 0x504967, 0x5947, 0x60216b]⟩,
  ⟨3884906, #[0x18e59c6700917098163d856218d6, 0x17338baa5586a058d626856, 0x426eacc2558d61a81626856, 0x100967, 0x7319c0338856218161a8d6, 0xe987338baa218521a8d6, 0x63a63989a148f6ea8d6, 0x30287b, 0x3821a7, 0x401963, 0x48016b]⟩,
  ⟨3887719, #[0xd1876e28529a8161ace250862, 0x38a1a9caa2c020594338862, 0x4c21a8aea28169a83348862, 0x100b47, 0x1803c7, 0x162cad229a9721a8321881a, 0x4e215c66a29620a8320688e, 0x302847, 0x28a5bd227281a18832, 0x210a286a0683348862, 0x484163, 0x6aa2d22728321881a, 0x1721abc60cd221881a, 0x605963, 0x6854c3, 0x1722bbc672d225b8020c862, 0x787047, 0x803c03, 0x8821a7]⟩,
  ⟨3891515, #[0x19b6319b0a4cb460987a0e802, 0x119b06d19324887a41802, 0x887a59812d186e, 0x641061eb4604822, 0x1810e3, 0x6e1283ad8b4748812, 0x282367, 0x300973, 0xd71984ac187a04966d1826, 0x4038c3, 0x48028f, 0x5dcc300b421b9061289a0487a, 0x8ca8ed8a2a3083a1b8120887a, 0x605867, 0x6852cf]⟩,
  ⟨3891547, #[0x2891989a1e8ea0083a, 0x7b19b628a8e20e802, 0x8006f, 0x38a0083a26d221aa2a, 0xe61a83b488028ab62, 0x20186f, 0x281133, 0x3061a8261ec66338020ea2a, 0x383067, 0x3084a39b8a6b89a04a2a0ed22, 0x484423, 0x132c2b46388023ac663389a1e83a, 0x585343]⟩,
  ⟨3891563, #[0x2323ab0700b8b0983a098021a82a, 0xd0c66c1a2a0ec260a8020986a, 0xc21623389b4886a, 0xc1962098ce1ad22, 0x1810e7, 0x6e3596226d22e986a, 0x2824c3, 0x5886ee9c261a8ce0689a, 0x383343, 0x232c182658c26e98020a86a, 0x484053, 0x5008eb, 0x5801af]⟩,
  ⟨3891571, #[0x44b6635baae98124887a0e822, 0x586719b621bc021a83a1e822, 0x802cf, 0x176e2b06d183a0487a48822, 0x106d887a48ba604822, 0x1100eb624882204d22, 0x282173, 0x1483ae286e8a8121e89a, 0x3832cf, 0x401913, 0x58668cb624cba61b87a0e822, 0x5048cf, 0x5811af]⟩,
  ⟨3895351, #[0x16ee28a6148625dce248b02, 0x1901e83a1897640b46, 0x7a18976c08520e922, 0x100847, 0xa8a61496e48b2338976, 0x201933, 0x2800b7, 0xe982a11b622383a05b0248d22, 0x383367, 0x1730082ac1812c88222997738922, 0x484423]⟩,
  ⟨3895355, #[0x7a30826c083a5d852, 0x901e976c08023883a, 0x80007, 0x19b8a389760887ac0876, 0x1814c3, 0x362e98c248b021e8220e976, 0x282367, 0x5c96ed88660e81638b0208d22, 0x383133, 0x1725b8f2c1b221983a05d2238822, 0x484423]⟩,
  ⟨3895387, #[0xe28e348b020e866b3822, 0x6238b488e20e802, 0xe9d22098560e8ce, 0x1008c3, 0x8338e615c660eace, 0x201c27, 0x28001b, 0x3a638b23488660883a, 0x18381b, 0x1a198e6e9822a2d22, 0x2306e987a, 0xe9a8a1e802, 0x585057, 0x28ae980238d22, 0x6860e7, 0xc180219826e9d22, 0x7870c3, 0x804b03, 0x88432b, 0x903367, 0xc0a8a938e6e286608d22, 0x28a0886b1987a, 0xa8624f, 0x93b8a00a8a09d22, 0xb8b0e7, 0x12d885619ba609d22, 0xc8c0c3, 0xd0a01b, 0xd890f7, 0xe09933, 0x3a63cb62068e3488660e822, 0x1a6b86ae98e619b6348822, 0xf8f0f7, 0xe1030b, 0x108ec23]⟩,
  ⟨3895399, #[0x367008b60e856c8d221a81618942, 0xeba6c1b221e86a0097618942, 0x3062980338b225b82a5d942, 0xc08161ace233942, 0x843223386a5d942, 0x20187b, 0xa623b2233ce250976, 0x302877, 0x109856c882a0e9765b942, 0x403847, 0x48128b, 0x500973, 0x5801af]⟩,
  ⟨3895403, #[0x138b061db46e29765086a0082a, 0x302eaba6d8ce20a82205962, 0x30ae9822d882a05d221a962, 0x1008f7, 0x180423, 0x1b09826e29625d86a1582a, 0x1dce2c88025d9423386a, 0x5658b225dce2098ce, 0x19015826d182a0e976, 0x40387b, 0x48308f, 0x502973, 0x58028b, 0x6021af]⟩,
  ⟨3895405, #[0x30a2db660e96ec8d222094205846, 0x2d83ad9b225b88250d2211816, 0x36620b22588e65b81611d22, 0xa62381639d22c8852, 0x190298265bd2215816, 0x201b03, 0x996ec882a0596215d22, 0x3028a3, 0x38128b, 0x400973, 0x4801af]⟩,
  ⟨3895406, #[0x4022db061d8f6c8d221186250816, 0x2db2a5b876c8d221885650816, 0x16e18b6215ce2588e606976, 0x1098e6c88f615976588ce, 0x1829b4621977388ce, 0x346398565dce2588ce, 0x282047, 0x30186b, 0x38128b, 0x400973, 0x4801af]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part12Safe : Family 1 11 odd13Part12 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Part13 : List Profile := [
  ⟨3895411, #[0x4e2d8b0258ba65d82a08902, 0x138876e2b025d82a08902, 0x60ce1eb460883a5d902, 0x100973, 0x18028b, 0x6c8ba6c19621e8225d902, 0x5882a5bb233890208976, 0x19b62d187a0883a40976, 0x383013, 0x402973, 0x482133, 0x172c281a5bb620a9625dce208902, 0x585423]⟩,
  ⟨3895414, #[0x38acab461e9620197640842, 0x2081db465d92210ce2, 0x52d18761897738902, 0x100867, 0x1b621090258b4738976, 0x201b67, 0x280173, 0x38a01b462984248b2a1e976, 0x33b2205b2a5b84248d22, 0x20406b, 0x483973, 0x503133, 0x172c096e84b62018a61097648ce2, 0x605c23]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Part13Safe : Family 1 11 odd13Part13 := by
  apply List.all_eq_true.mp
  decide +kernel

private def odd13Group0 := odd13Part01 ++ odd13Part02
private theorem odd13Group0Safe : Family 1 11 odd13Group0 := appendFamilies odd13Part01Safe odd13Part02Safe

private def odd13Group1 := odd13Part00 ++ odd13Group0
private theorem odd13Group1Safe : Family 1 11 odd13Group1 := appendFamilies odd13Part00Safe odd13Group0Safe

private def odd13Group2 := odd13Part03 ++ odd13Part04
private theorem odd13Group2Safe : Family 1 11 odd13Group2 := appendFamilies odd13Part03Safe odd13Part04Safe

private def odd13Group3 := odd13Part05 ++ odd13Part06
private theorem odd13Group3Safe : Family 1 11 odd13Group3 := appendFamilies odd13Part05Safe odd13Part06Safe

private def odd13Group4 := odd13Group2 ++ odd13Group3
private theorem odd13Group4Safe : Family 1 11 odd13Group4 := appendFamilies odd13Group2Safe odd13Group3Safe

private def odd13Group5 := odd13Group1 ++ odd13Group4
private theorem odd13Group5Safe : Family 1 11 odd13Group5 := appendFamilies odd13Group1Safe odd13Group4Safe

private def odd13Group6 := odd13Part08 ++ odd13Part09
private theorem odd13Group6Safe : Family 1 11 odd13Group6 := appendFamilies odd13Part08Safe odd13Part09Safe

private def odd13Group7 := odd13Part07 ++ odd13Group6
private theorem odd13Group7Safe : Family 1 11 odd13Group7 := appendFamilies odd13Part07Safe odd13Group6Safe

private def odd13Group8 := odd13Part10 ++ odd13Part11
private theorem odd13Group8Safe : Family 1 11 odd13Group8 := appendFamilies odd13Part10Safe odd13Part11Safe

private def odd13Group9 := odd13Part12 ++ odd13Part13
private theorem odd13Group9Safe : Family 1 11 odd13Group9 := appendFamilies odd13Part12Safe odd13Part13Safe

private def odd13Group10 := odd13Group8 ++ odd13Group9
private theorem odd13Group10Safe : Family 1 11 odd13Group10 := appendFamilies odd13Group8Safe odd13Group9Safe

private def odd13Group11 := odd13Group7 ++ odd13Group10
private theorem odd13Group11Safe : Family 1 11 odd13Group11 := appendFamilies odd13Group7Safe odd13Group10Safe

private def odd13Group12 := odd13Group5 ++ odd13Group11
private theorem odd13Group12Safe : Family 1 11 odd13Group12 := appendFamilies odd13Group5Safe odd13Group11Safe

private def odd13 := odd13Group12
private theorem odd13Safe : Family 1 11 odd13 := odd13Group12Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem odd13Complete : validMasks 22 13 = SparseEnumeration.sparseListed (odd13.map Profile.word) := by
  decide +kernel

private def even14Part00 : List Profile := [
  ⟨6003255, #[0x8e02ca2a889b0080238916, 0x3c2b091638802, 0x168f08e330802, 0x10088f, 0xf0ac23882e26916, 0x201a2b, 0x4021082e26ac238916, 0x302847, 0x2ea4e00c02a889a38916, 0x403a47, 0x4802cb, 0x9186ab09030080b2889a09916, 0x585093, 0x93842058124289a0b916, 0x108e242b069382e26916, 0x7068f7, 0x2a4a20580255916, 0x42b0a5580245816, 0x8882c3, 0x24ebb8163895600916, 0x989087, 0xa88420b8e22681728916, 0xa8a10f, 0xb07a47, 0xb85ba7, 0xc063a3]⟩,
  ⟨6003259, #[0x46b0ca30094e3095600916, 0x102a8a4f0082e1b8a311916, 0x801b3, 0x2a240a4e1b8560b8a311916, 0xb084615a2a309560bcc2, 0x1029394e2895645802, 0x2c2458c25382e, 0x9c14f3082e, 0x8a96e0b916, 0x403b2b, 0x483007, 0x2ea2a30ac20b916, 0x585047, 0x6029e7, 0x68206b, 0x701be7, 0x781307, 0x3a68aca2428162891655802, 0xc290a8a9560591628802, 0xc4a22881645956, 0x1289162881600956, 0xa09807, 0x10b288a20081655916, 0xb0aac3, 0xb89013, 0xc08b2b, 0x2a21581693a2b11802458a2, 0x8d013, 0xd8c90f, 0xe083a3]⟩,
  ⟨7033703, #[0x15a0292b869184209b0a48d22, 0xab83748842c284ada922, 0x5584a92a4e5492301842, 0x100a6b, 0xd86eda94348b0a, 0x6e92a4eda942, 0x230da802c2942, 0x30284f, 0x382213, 0x429284a48b6b48b0a, 0x4840f3, 0x500857, 0x581947, 0x600327, 0x15b269295291826c2d2248842, 0x7a2ae10922e1b0a09d22, 0x2af48b0a1095223836, 0x24eab8265492210d22, 0x888127, 0x907b27, 0x3c98610d2250b0ada836, 0xab8b62192200b86c2d22, 0xa8a127, 0xb09947, 0xb871f3, 0xc069e3]⟩,
  ⟨7220461, #[0x422a08ae48acea3c8209876, 0x282059362b98a09d221dc82, 0x80233, 0x2ab20883488161d836, 0x16948c821d826, 0x5222bc821d836, 0x28200b, 0x20c821dd2205836, 0x383423, 0x401a63, 0x2aaa628360587720d22, 0x504a33, 0x18eaa98a488834883720876, 0x6058c7, 0x6811ef, 0x698b10ace98876, 0x638ceb3876, 0xc0ce18ace, 0x88808b, 0x2621dc4233ace, 0x989467, 0xa07c27, 0x4222b8cf208760dd22, 0xb0aa87, 0x9881a4d98b10836b3862, 0xc0bb4b, 0x422aa922338af20d221d836, 0xd0c973, 0x10d887, 0xe07183]⟩,
  ⟨7452855, #[0x9b83ae88960381a40b2a10d02, 0x862c896f09033880255b2a, 0xca8974089200902, 0x9a09740802ca902, 0x181087, 0x3a2490225842cad02, 0x2820b3, 0xe902248961095738b2a, 0x3832a3, 0x400b07, 0x4802e7, 0x86f088a2584600ce2ca956, 0xea32a2281a55802, 0x9b82655ce2ca842, 0x686087, 0xe272ce205b2a00956, 0x787107, 0x3884600a6e25ce255b2a, 0x88810f, 0x90594f, 0x862cbc22595600ce2ca88a, 0x8a107, 0xa89ae7, 0xb0522b]⟩,
  ⟨7461431, #[0x3829289a5484638aae00ce2, 0x2ca1aa4a3daae2683211ce2, 0x80093, 0x2bc23d8033890226aee, 0xa00b833889a40aee, 0x9c0033894ebb902, 0x268ba4082738aee, 0x30280b, 0x382363, 0x401b07, 0x1f2d88e20c846bb85626ce2, 0x504893, 0x5811e7, 0xc195200856268f738846, 0xc056108f654ce205956, 0x706813, 0x87ac3, 0x9290e939521589a38842, 0xd883292856938e340842, 0x90882f, 0x50988f, 0xa081e7, 0xa862c7]⟩,
  ⟨7562603, #[0xd61395300a0b408023980a, 0x13aaf3898e02c46008f2, 0x8a04f38c0239c4602802, 0x100947, 0x180327, 0x4d946328f289c4602c0200ce2, 0x282053, 0x4e232b6b0084a0080a, 0x7012d0202be2, 0x28e328aef884a, 0x4842af, 0x55a8e12be20080a, 0x585033, 0x603953, 0x1395738802da80a12c02, 0x706937, 0xdaa27388f23280b00802, 0xdb6a328f22bc0338806, 0x8880c7, 0x907b27, 0xc98ce138ca12ce31180b00802, 0xa09947, 0xa83343]⟩,
  ⟨7576119, #[0x46f989a93aa30080238916, 0xbbb2a1b9160b902, 0xf0ca81340802, 0x32a0b94e40916, 0x18122b, 0x200acb, 0x122680a09b2abb916, 0x3028bb, 0x119e653aee00b2a38916, 0x403a47, 0x480307, 0x22b11b0aa884638c0245802, 0x1e64089a9384300aee09916, 0x60590f, 0x6853a3, 0x1baca938565591609846, 0x2a24e558029ac02, 0x13895600a6b00902, 0x88808f, 0x24e118e24580255c02, 0x989087, 0xa07813, 0xa8590b, 0x1f2b084615b0a04c4600916, 0xc289a118e300aee45802, 0x484300a4e26826bb916, 0xc8c10f, 0xd0b887, 0xd8b1e7, 0xe07093]⟩,
  ⟨7744743, #[0x8cce2488ae0ec4603876, 0x2c260ec424880e1dd02, 0x801ef, 0x5298c264d80a8c82740876, 0x1813e7, 0x18b10826a0d030994a48842, 0xb09c421dd020d922, 0x108374094b08922, 0xda0ae0dd0252922, 0x40398f, 0x4833e7, 0x11084a02c262287740836, 0x58518b, 0x602a63, 0x682287, 0x426b3a82a38af1092209876, 0x2aa62ce248c42b38ae09876, 0x8079c7, 0x109a866b80f4088b10876, 0xe81ab388b10876, 0x8ab39af08876, 0xb022a3340802, 0xa8a18b, 0xb09c27, 0x4e20ec42b388a03876, 0xc0b887, 0xc891c7, 0x4266b836038ae48d0310876, 0xd8d167, 0xe08893, 0xe87183]⟩,
  ⟨7744749, #[0xa0ce2b3c420e81620876, 0x138c46058820d876, 0xda08205d020d876, 0x100897, 0xa03c420583740876, 0x201aab, 0x2801ef, 0x138c42039662bace0e876, 0x2bce308966aa83ab3876, 0x403897, 0x4831c7, 0x71b4a98c22ea9222083b11876, 0x5850c7, 0xea8cf408ae4883710876, 0x12338ace0ea6310876, 0x9894310ace0e876, 0x2329894340876, 0x2898a321dd02, 0x888123, 0x90798b, 0x987427, 0xa069c7, 0xceeaa622083648d0310876, 0xb0a8eb, 0xb85893, 0xc06183]⟩,
  ⟨7744967, #[0x16625ce284c22039360e842, 0x1ee849660388b108433883a, 0x8018f, 0x4ad296a2584e0ea1309842, 0x9c137388963c84205836, 0x8c8f2258162b84f38802, 0x28218b, 0x301a63, 0x381287, 0x11181a1083b0880e, 0x314081b0880e, 0x1b40c220080e, 0x585077, 0x60498b, 0x3ab409821083b0880e, 0x7069c3, 0xea96225d0210c220e80e, 0x807967, 0x880093, 0x1666083a03c271084f40842, 0x981893, 0xa09287, 0xa841a7]⟩,
  ⟨7769799, #[0x3e6f18f6a296210d020d88a, 0xb396203ce2228ba0da8a, 0x111962a28f73883622842, 0x100873, 0x180367, 0x110bc74088e3d8420d88a, 0x1c03740bc67a8ba, 0x5c3c67a837408ba, 0x383443, 0x4427a84205d0222836, 0x484013, 0x5029ef, 0x1eb119623dc233884222836, 0x6059af, 0x682187, 0x1119c6a28923dce20088a, 0x2ce24c233884a22802, 0x6a0f600d0222c22, 0x228f60089340c22, 0x908be7, 0x988193, 0xa07a83, 0xa967, 0x2389a608f6bbc222e88b38802, 0xb8b187, 0xc0718b]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Part00Safe : Family 0 10 even14Part00 := by
  apply List.all_eq_true.mp
  decide +kernel

private def even14 := even14Part00
private theorem even14Safe : Family 0 10 even14 := even14Part00Safe

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem even14Complete : validMasks 23 14 = SparseEnumeration.sparseListed (even14.map Profile.word) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem evenLimit : search 23 0 [] 15 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem oddLimit : search 22 0 [] 14 = false := by decide +kernel

theorem upper45 (s : Nat → Bool) (free : Free s 45) : count s 0 45 ≤ 24 := by
  have total := count_halves s
  have eBound : count (part s 0) 0 23 ≤ 14 :=
    upper_of_search evenLimit (restricted free 0 23 (fun j h => by omega))
  have oBound : count (part s 1) 0 22 ≤ 13 :=
    upper_of_search oddLimit (restricted free 1 22 (fun j h => by omega))
  by_cases many : 13 ≤ count (part s 0) 0 23
  · rcases (show count (part s 0) 0 23 = 13 ∨ count (part s 0) 0 23 = 14 by omega) with h | h
    · have limit : count (part s 1) 0 22 ≤ 11 :=
        family_bound free 0 13 11 (by decide) even13 even13Complete even13Safe h
      omega
    · have limit : count (part s 1) 0 22 ≤ 10 :=
        family_bound free 0 14 10 (by decide) even14 even14Complete even14Safe h
      omega
  · by_cases high : 13 ≤ count (part s 1) 0 22
    · have eq : count (part s 1) 0 22 = 13 := by omega
      have limit : count (part s 0) 0 23 ≤ 11 :=
        family_bound free 1 13 11 (by decide) odd13 odd13Complete odd13Safe eq
      omega
    · omega

end OMA.Erdos142Parity45

open OMA.Erdos142Physical.FourTermInterval OMA.Erdos142Physical.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro T inside free
  let s := selected T
  obtain ⟨left,right⟩ := half_counts inside
  have legal : Free s 90 := selected_free free 90
  have both (t : Nat → Bool) (ok : Free t 90) : count t 0 45 ≤ 24 :=
    OMA.Erdos142Parity45.upper45 t (fun a d hd bound => ok a d hd (by omega))
  have lc := both s legal
  have rc := both (backwards s) (backwards_free legal)
  have swap : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
  rw [swap] at rc
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  exact max_le (left ▸ lc) (right ▸ rc)
