module
prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Lean
public section

namespace OMA.Erdos142P23

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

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

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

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

namespace FourTermInterval
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]
end FourTermInterval

namespace FourTermInterval.ForwardCap44
open FourTermInterval.Capped
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap1 : Capped.CapsValid [0, 1] := Capped.extend Capped.first (Capped.next Capped.first (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap2 : Capped.CapsValid [0, 1, 2] := Capped.extend cap1 (Capped.next cap1 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap3 : Capped.CapsValid [0, 1, 2, 3] := Capped.extend cap2 (Capped.next cap2 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap4 : Capped.CapsValid [0, 1, 2, 3, 3] := Capped.extend cap3 (Capped.upper cap3 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap5 : Capped.CapsValid [0, 1, 2, 3, 3, 4] := Capped.extend cap4 (Capped.next cap4 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap6 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5] := Capped.extend cap5 (Capped.next cap5 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap7 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5] := Capped.extend cap6 (Capped.upper cap6 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap8 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6] := Capped.extend cap7 (Capped.next cap7 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap9 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7] := Capped.extend cap8 (Capped.next cap8 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap10 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8] := Capped.extend cap9 (Capped.next cap9 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap11 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8] := Capped.extend cap10 (Capped.upper cap10 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap12 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8] := Capped.extend cap11 (Capped.upper cap11 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap13 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9] := Capped.extend cap12 (Capped.next cap12 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap14 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9] := Capped.extend cap13 (Capped.upper cap13 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap15 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10] := Capped.extend cap14 (Capped.next cap14 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap16 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10] := Capped.extend cap15 (Capped.upper cap15 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap17 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11] := Capped.extend cap16 (Capped.next cap16 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap18 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11] := Capped.extend cap17 (Capped.upper cap17 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap19 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12] := Capped.extend cap18 (Capped.next cap18 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap20 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12] := Capped.extend cap19 (Capped.upper cap19 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap21 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13] := Capped.extend cap20 (Capped.next cap20 (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem cap22 : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13] := Capped.extend cap21 (Capped.upper cap21 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem all : Capped.CapsValid [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14] := Capped.extend cap22 (Capped.next cap22 (by decide))
end FourTermInterval.ForwardCap44

namespace FourTermInterval

/-- Occupancy along an explicit list of physical board sites. -/
def marked (s : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if s x then 1 else 0) + marked s xs

def sites (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: sites (a+1) n

theorem marked_le_length (s : Nat → Bool) (xs : List Nat) :
    marked s xs ≤ xs.length := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih =>
    cases h : s x <;> simp [marked, h] <;> omega

theorem marked_sites (s : Nat → Bool) (a n : Nat) :
    marked s (sites a n) = count s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [sites, marked, count, ih]

theorem sites_inside (a n : Nat) {x : Nat} (hx : x ∈ sites a n) :
    a ≤ x ∧ x < a+n := by
  induction n generalizing a with
  | zero => simp [sites] at hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with first | later
    · omega
    · have step := ih (a+1) later
      omega

theorem marked_append (s : Nat → Bool) (xs ys : List Nat) :
    marked s (xs++ys) = marked s xs + marked s ys := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih => simp only [List.cons_append, marked, ih, Nat.add_assoc]

/-- Words whose omission follows directly from one AP with the fixed choices. -/
theorem filter_preserves_count {s : Nat → Bool} {n : Nat} (free : Free s n)
    (xs fixedSites : List Nat) (within : ∀ x ∈ xs, x < n)
    (held : ∀ x ∈ fixedSites, s x = true) :
    marked s (xs.filter (allowed fixedSites)) = marked s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => within y (by simp [hy]))
    by_cases yes : allowed fixedSites x = true
    · simp [List.filter_cons, yes, marked, tail]
    · have off : s x = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact yes (allowed_of_free free (within x (by simp)) on held)
      simp [List.filter_cons, yes, marked, off, tail]

/-- Test whether enough further sites can be selected from the punctured region. -/
def reaches : List Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _+1 => false
  | x :: xs, prior, need+1 =>
    decide (need+1 ≤ xs.length+1) &&
      (reaches xs prior (need+1) || (allowed prior x && reaches xs (x::prior) need))

theorem reaches_of_enough {s : Nat → Bool} {n : Nat} (free : Free s n)
    (xs prior : List Nat) (need : Nat)
    (within : ∀ x ∈ xs, x < n) (held : ∀ x ∈ prior, s x = true)
    (enough : need ≤ marked s xs) : reaches xs prior need = true := by
  induction xs generalizing prior need with
  | nil =>
    cases need with
    | zero => rfl
    | succ k => simp [marked] at enough
  | cons x xs ih =>
    cases need with
    | zero => rfl
    | succ k =>
      have cap := Nat.le_trans enough (marked_le_length s (x::xs))
      have feasible : k+1 ≤ xs.length+1 := by simpa using cap
      have inside : ∀ y ∈ xs, y<n := fun y hy => within y (by simp [hy])
      simp only [reaches, feasible, decide_true, Bool.true_and, Bool.or_eq_true_iff,
        Bool.and_eq_true_iff]
      cases hc : s x with
      | false =>
        apply Or.inl
        apply ih prior (k+1) inside held
        simpa [marked, hc] using enough
      | true =>
        apply Or.inr
        refine ⟨allowed_of_free free (within x (by simp)) hc held, ?_⟩
        apply ih (x::prior) k inside
        · intro y hy
          rcases List.mem_cons.mp hy with eq | inTail
          · simpa [eq] using hc
          · exact held y inTail
        · simp [marked, hc] at enough
          omega

/-- A certified interval of length `len` leaves only two explicit complementary lists.
If the small exact search excludes one more occupied site in those lists, the
entire right-half bound follows. -/
theorem punctured_bound {s : Nat → Bool} {N : Nat} (free : Free s N)
    (start pre len post cap limit : Nat) (prior : List Nat)
    (within : start+pre+len+post ≤ N) (held : ∀ x ∈ prior, s x = true)
    (interval : count s (start+pre) len ≤ cap)
    (tested : reaches (((sites start pre) ++ sites (start+pre+len) post).filter (allowed prior))
      prior (limit+1) = false) :
    count s start (pre+len+post) ≤ cap+limit := by
  let outside := sites start pre ++ sites (start+pre+len) post
  have inside : ∀ x ∈ outside, x < N := by
    intro x hx
    rcases List.mem_append.mp hx with earlier | later
    · have h := sites_inside start pre earlier
      omega
    · have h := sites_inside (start+pre+len) post later
      omega
  have outer : marked s outside ≤ limit := by
    by_cases small : marked s outside ≤ limit
    · exact small
    · have large : limit+1 ≤ marked s (outside.filter (allowed prior)) := by
        rw [filter_preserves_count free outside prior inside held]
        omega
      have retained : ∀ x ∈ outside.filter (allowed prior), x < N :=
        fun x hx => inside x (List.mem_filter.mp hx).1
      have collision := reaches_of_enough free _ prior (limit+1) retained held large
      change reaches (outside.filter (allowed prior)) prior (limit+1) = false at tested
      rw [tested] at collision
      contradiction
  simp only [outside, marked_append, marked_sites] at outer
  rw [count_append s start (pre+len) post, count_append s start pre len]
  simpa only [Nat.add_assoc] using (show count s start pre +
      count s (start+pre) len + count s (start+(pre+len)) post ≤ cap+limit by
    rw [←Nat.add_assoc start pre len]
    omega)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem hereditary_28415560778983 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([0, 1, 2, 5, 6, 7, 10, 19, 21, 22, 24, 25, 35, 36, 38, 39, 40, 43, 44] : List Nat), s i = true) :
    count s 45 45 ≤ 18 := by
  have small : count s (45+27) 18 ≤ 11 :=
    Capped.bound_sound ForwardCap44.all free (45+27) 18 (by decide)
  exact punctured_bound free 45 27 18 0 11 7
    [0, 1, 2, 5, 6, 7, 10, 19, 21, 22, 24, 25, 35, 36, 38, 39, 40, 43, 44] (by decide) held small (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem hereditary_29992845606935 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([0, 1, 2, 4, 15, 19, 21, 22, 23, 30, 32, 33, 34, 38, 40, 41, 43, 44] : List Nat), s i = true) :
    count s 45 45 ≤ 18 := by
  have small : count s (45+25) 20 ≤ 12 :=
    Capped.bound_sound ForwardCap44.all free (45+25) 20 (by decide)
  exact punctured_bound free 45 25 20 0 12 6
    [0, 1, 2, 4, 15, 19, 21, 22, 23, 30, 32, 33, 34, 38, 40, 41, 43, 44] (by decide) held small (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem hereditary_24800245842486 {s : Nat → Bool} (free : Free s 90)
    (held : ∀ i ∈ ([1, 2, 4, 5, 9, 19, 20, 22, 23, 24, 30, 33, 34, 35, 39, 41, 42, 44] : List Nat), s i = true) :
    count s 45 45 ≤ 18 := by
  have small : count s (45+23) 22 ≤ 13 :=
    Capped.bound_sound ForwardCap44.all free (45+23) 22 (by decide)
  exact punctured_bound free 45 23 22 0 13 5
    [1, 2, 4, 5, 9, 19, 20, 22, 23, 24, 30, 33, 34, 35, 39, 41, 42, 44] (by decide) held small (by decide +kernel)

end FourTermInterval
end OMA.Erdos142P23

#print axioms OMA.Erdos142P23.FourTermInterval.hereditary_28415560778983
#print axioms OMA.Erdos142P23.FourTermInterval.hereditary_29992845606935
#print axioms OMA.Erdos142P23.FourTermInterval.hereditary_24800245842486
