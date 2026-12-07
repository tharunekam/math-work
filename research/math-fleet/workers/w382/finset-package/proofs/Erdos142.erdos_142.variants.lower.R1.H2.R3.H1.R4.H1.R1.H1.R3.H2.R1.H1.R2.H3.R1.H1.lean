import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1
import Mathlib.Tactic

namespace OMA.Erdos142Coverage23

open OMA.Erdos142Physical.FourTermInterval
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1 (halfWord catalogue)

inductive Rows where
  | empty
  | single (word : Nat)
  | fork (size cut : Nat) (left right : Rows)

def Rows.size : Rows → Nat
  | .empty => 0
  | .single _ => 1
  | .fork size _ _ _ => size

def join (l r : Rows) : Rows :=
  if l.size = 0 then r else if r.size = 0 then l else .fork (l.size+r.size) l.size l r

inductive At : Rows → Nat → Nat → Prop where
  | single (x : Nat) : At (.single x) 0 x
  | left {t u : Rows} {n k i x : Nat} : At t i x → i < k → At (.fork n k t u) i x
  | right {t u : Rows} {n k i x : Nat} : At u i x → At (.fork n k t u) (k+i) x

def Entry (t : Rows) (x : Nat) : Prop := ∃ i, i < t.size ∧ At t i x

theorem entry_join_left {l r : Rows} {x : Nat} (h : Entry l x) : Entry (join l r) x := by
  obtain ⟨i, hi, hr⟩ := h
  have hl : l.size ≠ 0 := by omega
  by_cases hz : r.size = 0
  · simpa [join,hl,hz] using (show Entry l x from ⟨i,hi,hr⟩)
  · simp only [join,hl,hz,ite_false]
    exact ⟨i,by change i < l.size + r.size; omega,At.left hr hi⟩

theorem entry_join_right {l r : Rows} {x : Nat} (h : Entry r x) : Entry (join l r) x := by
  obtain ⟨i, hi, hr⟩ := h
  have hz : r.size ≠ 0 := by omega
  by_cases hl : l.size = 0
  · simpa [join,hl] using (show Entry r x from ⟨i,hi,hr⟩)
  · simp only [join,hl,hz,ite_false]
    exact ⟨l.size+i,by change l.size+i < l.size+r.size; omega,At.right hr⟩

def pack (pred : Nat → Bool) : Rows → Nat
  | .empty => 0
  | .single x => if pred x then 1 else 0
  | .fork _ k l r => (pack pred l % 2^k) ||| (pack pred r <<< k)

theorem pack_at {t : Rows} {i x : Nat} (row : At t i x) (pred : Nat → Bool) :
    (pack pred t).testBit i = pred x := by
  induction row with
  | single x => cases h : pred x <;> simp [pack,h]
  | @left t u n k i x _ hi ih =>
    simp [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      hi,show ¬k ≤ i by omega,ih]
  | @right t u n k i x _ ih =>
    simp [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      show ¬k+i<k by omega,show k≤k+i by omega,ih]

def every (test : Nat → Bool) : Rows → Bool
  | .empty => true
  | .single x => test x
  | .fork _ _ l r => every test l && every test r

theorem every_at {t : Rows} {i x : Nat} (row : At t i x) (test : Nat → Bool)
    (h : every test t = true) : test x = true := by
  induction row with
  | single => exact h
  | left _ _ ih => exact ih (Bool.and_eq_true.mp h).1
  | right _ ih => exact ih (Bool.and_eq_true.mp h).2

def inspect (test : Nat → Bool) : Rows → Nat → Bool
  | .empty, _ => true
  | .single x, bits => bits == 0 || test x
  | .fork _ k l r, bits =>
    bits == 0 || (inspect test l (bits % 2^k) && inspect test r (bits >>> k))

theorem inspect_at {t : Rows} {i x : Nat} (row : At t i x) (test : Nat → Bool)
    (bits : Nat) (hit : bits.testBit i = true) (ok : inspect test t bits = true) :
    test x = true := by
  induction row generalizing bits with
  | single =>
    have ne : bits ≠ 0 := by rintro rfl; simp at hit
    simpa [inspect,ne] using ok
  | @left t u n k i x _ hi ih =>
    have ne : bits ≠ 0 := by rintro rfl; simp at hit
    have pair : inspect test t (bits % 2^k) = true ∧ inspect test u (bits >>> k) = true := by
      simpa [inspect,ne] using ok
    exact ih _ (by simpa [Nat.testBit_mod_two_pow,hi] using hit) pair.1
  | @right t u n k i x _ ih =>
    have ne : bits ≠ 0 := by rintro rfl; simp at hit
    have pair : inspect test t (bits % 2^k) = true ∧ inspect test u (bits >>> k) = true := by
      simpa [inspect,ne] using ok
    exact ih _ (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using hit) pair.2

def aligned (w d : Nat) : Nat := ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def clean (n w : Nat) : Bool :=
  (List.range' 1 ((n-1)/3)).all (fun d => aligned w d == 0)

def Fits (s : Nat → Bool) (j w : Nat) : Prop :=
  ∀ i, w.testBit i = (if i<j then s i else false)

theorem clean_of_fits {s : Nat → Bool} {n j w : Nat} (free : Free s n)
    (fixed : Fits s j w) (room : j≤n) : clean n w = true := by
  have known (i : Nat) (h : w.testBit i = true) : i<n ∧ s i=true := by
    rw [fixed i] at h
    split at h
    · exact ⟨by omega,h⟩
    · contradiction
  apply List.all_eq_true.mpr
  intro d member
  have positive := (List.mem_range'_1.mp member).1
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  have shift (v k : Nat) : (v >>> k).testBit i = v.testBit (i+k) := by
    simp [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [aligned,Nat.testBit_and,shift,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := bad
  exact free i d (by omega) (known _ t).1 (known _ x).2 (known _ y).2 (known _ z).2 (known _ t).2

theorem fits_skip {s : Nat → Bool} {j w : Nat} (h : Fits s j w) (off : s j=false) :
    Fits s (j+1) w := by
  intro i
  rw [h i]
  by_cases p : i<j
  · simp [p,show i<j+1 by omega]
  · by_cases eq : i=j
    · subst i; simp [off]
    · simp [p,show ¬i<j+1 by omega]

theorem fits_take {s : Nat → Bool} {j w : Nat} (h : Fits s j w) (on : s j=true) :
    Fits s (j+1) (w ||| 2^j) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_two_pow,h i]
  by_cases p : i<j
  · simp [p,show i<j+1 by omega,show j≠i by omega,show i≠j by omega]
  · by_cases eq : i=j
    · subst i; simp [on]
    · simp [p,eq,Ne.symm eq,show ¬i<j+1 by omega]

def build (n k : Nat) : Nat → Nat → Nat → Nat → Rows
  | 0, _, w, used => if used=k then .single w else .empty
  | left+1, j, w, used =>
    if k<used ∨ used+(left+1)<k then .empty else
    join (build n k left (j+1) w used)
      (let v := w ||| 2^j
       if clean n v then build n k left (j+1) v (used+1) else .empty)

theorem count_room (s : Nat → Bool) (j left : Nat) : count s j left ≤ left := by
  induction left generalizing j with
  | zero => simp [count]
  | succ left ih =>
    have tail := ih (j+1)
    cases h : s j <;> simp [count,h] <;> omega

theorem build_entry (s : Nat → Bool) (n k : Nat) (free : Free s n)
    (left j w used : Nat) (room : j+left=n) (fixed : Fits s j w)
    (sum : used+count s j left=k) :
    ∃ v, Entry (build n k left j w used) v ∧ Fits s n v := by
  induction left generalizing j w used with
  | zero =>
    have eq : used=k := by simpa [count] using sum
    have jn : j=n := by omega
    subst j
    exact ⟨w,by simpa [build,eq] using (show Entry (.single w) w from ⟨0,by change 0<1; omega,At.single w⟩),fixed⟩
  | succ left ih =>
    have cap := count_room s j (left+1)
    have enough : ¬(k<used ∨ used+(left+1)<k) := by omega
    rw [build,if_neg enough]
    cases choice : s j with
    | false =>
      have next : used+count s (j+1) left=k := by simpa [count,choice] using sum
      obtain ⟨v,mem,agree⟩ := ih (j+1) w used (by omega) (fits_skip fixed choice) next
      exact ⟨v,entry_join_left mem,agree⟩
    | true =>
      have next : (used+1)+count s (j+1) left=k := by
        simp [count,choice] at sum
        omega
      have agree := fits_take fixed choice
      have legal := clean_of_fits free agree (by omega)
      obtain ⟨v,mem,done⟩ := ih (j+1) (w ||| 2^j) (used+1) (by omega) agree next
      exact ⟨v,entry_join_right (by simpa [legal] using mem),done⟩

def family (n k : Nat) : Rows := build n k n 0 0 0

theorem family_entry (s : Nat → Bool) (n : Nat) (free : Free s n) :
    ∃ v, Entry (family n (count s 0 n)) v ∧ Fits s n v := by
  exact build_entry s n _ free n 0 0 0 (by omega) (by intro i; simp) (by omega)

def columns (t : Rows) : Array Nat := #[
  pack (fun w => w.testBit 0) t,
  pack (fun w => w.testBit 1) t,
  pack (fun w => w.testBit 2) t,
  pack (fun w => w.testBit 3) t,
  pack (fun w => w.testBit 4) t,
  pack (fun w => w.testBit 5) t,
  pack (fun w => w.testBit 6) t,
  pack (fun w => w.testBit 7) t,
  pack (fun w => w.testBit 8) t,
  pack (fun w => w.testBit 9) t,
  pack (fun w => w.testBit 10) t,
  pack (fun w => w.testBit 11) t,
  pack (fun w => w.testBit 12) t,
  pack (fun w => w.testBit 13) t,
  pack (fun w => w.testBit 14) t,
  pack (fun w => w.testBit 15) t,
  pack (fun w => w.testBit 16) t,
  pack (fun w => w.testBit 17) t,
  pack (fun w => w.testBit 18) t,
  pack (fun w => w.testBit 19) t,
  pack (fun w => w.testBit 20) t,
  pack (fun w => w.testBit 21) t,
  pack (fun w => w.testBit 22) t]

def column (cs : Array Nat) (i : Nat) : Nat := cs[i]?.getD 0

theorem column_at {t : Rows} {j y : Nat} (row : At t j y) (k : Nat) (small : k<23) :
    (column (columns t) k).testBit j = y.testBit k := by
  interval_cases k <;> exact pack_at row _

def physical (f x y i : Nat) : Bool :=
  if i%2=f then x.testBit (i/2) else y.testBit (i/2)

def cells (e : Nat × Nat) : List Nat :=
  [e.1,e.1+e.2,e.1+2*e.2,e.1+3*e.2]

def edges : List (Nat × Nat) :=
  (List.range 45).flatMap fun a => ((List.range' 1 14).filter (fun d =>
    d % 2 == 1 && a+3*d < 45)).map (fun d => (a,d))

private theorem valid_edges : edges.all (fun e => decide (0<e.2 ∧ e.1+3*e.2<45)) = true := by
  decide +kernel

def fixedOn (f x : Nat) (r : List Nat) : Bool :=
  r.all fun i => if i%2=f then x.testBit (i/2) else true

def varying (f ones : Nat) (cs : Array Nat) : List Nat → Nat
  | [] => ones
  | i::tail =>
    if i%2=f then varying f ones cs tail
    else column cs (i/2) &&& varying f ones cs tail

def prepared (t : Rows) (f : Nat) : List (List Nat × Nat) :=
  let ones := 2^t.size-1
  let cs := columns t
  edges.map fun e => (cells e,varying f ones cs (cells e))

theorem varying_at {t : Rows} {j y : Nat} (row : At t j y) (hj : j<t.size)
    (f : Nat) (r : List Nat) (bound : ∀ i∈r, i<45) :
    (varying f (2^t.size-1) (columns t) r).testBit j =
      r.all (fun i => if i%2=f then true else y.testBit (i/2)) := by
  induction r with
  | nil => simp [varying,Nat.testBit_two_pow_sub_one,hj]
  | cons i r ih =>
    have small : i/2<23 := by have := bound i (by simp); omega
    have tail := ih (fun k hk => bound k (by simp [hk]))
    by_cases eq : i%2=f <;> simp [varying,eq,Nat.testBit_and,tail,column_at row _ small]

theorem prepared_safe {t : Rows} {j y : Nat} (row : At t j y) (hj : j<t.size)
    (f x : Nat) (free : Free (physical f x y) 45)
    (r : List Nat × Nat) (member : r ∈ prepared t f) (on : fixedOn f x r.1 = true) :
    r.2.testBit j = false := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  have valid := of_decide_eq_true ((List.all_eq_true.mp valid_edges) e he)
  have bound (i : Nat) (inside : i∈cells e) : i<45 := by
    simp [cells] at inside
    rcases inside with h|h|h|h <;> omega
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [varying_at row hj f _ bound] at bad
  have all (i : Nat) (hi : i∈cells e) : physical f x y i=true := by
    have fixed := (List.all_eq_true.mp on) i hi
    have varyingBit := (List.all_eq_true.mp bad) i hi
    by_cases eq : i%2=f
    · simpa [physical,eq] using fixed
    · simpa [physical,eq] using varyingBit
  exact free e.1 e.2 valid.1 valid.2 (all _ (by simp [cells]))
    (all _ (by simp [cells])) (all _ (by simp [cells])) (all _ (by simp [cells]))

def survivors (f x : Nat) : List (List Nat × Nat) → Nat → Nat
  | [], b => b
  | (r,blocked)::tail, b =>
    if b=0 then 0 else
      survivors f x tail (if fixedOn f x r then b ^^^ (b &&& blocked) else b)

theorem survivor_at (f x j : Nat) (rs : List (List Nat × Nat)) (bits : Nat)
    (hit : bits.testBit j=true)
    (safe : ∀ r∈rs, fixedOn f x r.1=true → r.2.testBit j=false) :
    (survivors f x rs bits).testBit j=true := by
  induction rs generalizing bits with
  | nil => exact hit
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    have ne : bits≠0 := by rintro rfl; simp at hit
    rw [survivors,if_neg ne]
    apply ih
    · cases on : fixedOn f x a with
      | false => simpa [on] using hit
      | true =>
        have off := safe (a,b) (by simp) on
        simpa [on,Nat.testBit_xor,Nat.testBit_and,hit,off]
    · exact fun r hr h => safe r (by simp [hr]) h

def goes (f : Nat) (x y : Nat) : Bool :=
  decide (halfWord (physical f x y) 0 45 ∈ catalogue)

def audit (f : Nat) (xs ys : Rows) : Bool :=
  let rows := prepared ys f
  let ones := 2^ys.size-1
  every (fun x => inspect (goes f x) ys (survivors f x rows ones)) xs

theorem audit_sound {f : Nat} {xs ys : Rows} {x y : Nat} (hx : Entry xs x)
    (hy : Entry ys y) (free : Free (physical f x y) 45) (ok : audit f xs ys=true) :
    halfWord (physical f x y) 0 45 ∈ catalogue := by
  obtain ⟨i,_,rx⟩ := hx
  obtain ⟨j,hj,ry⟩ := hy
  have chk := every_at rx _ ok
  have h := survivor_at f x j (prepared ys f) (2^ys.size-1)
    (by simp [Nat.testBit_two_pow_sub_one,hj]) (prepared_safe ry hj f x free)
  exact of_decide_eq_true (inspect_at ry _ _ h chk)

def slice (s : Nat → Bool) (f i : Nat) := s (2*i+f)
def halfLength (f : Nat) := if f=0 then 23 else 22

theorem slice_free {s : Nat → Bool} (free : Free s 45) (f : Nat) (hf : f<2) :
    Free (slice s f) (halfLength f) := by
  intro a d pos within h₀ h₁ h₂ h₃
  have endpoint : 2*(a+3*d)+f<45 := by
    unfold halfLength at within; split at within <;> omega
  have e₁ : 2*a+f+2*d=2*(a+d)+f := by omega
  have e₂ : 2*a+f+2*(2*d)=2*(a+2*d)+f := by omega
  have e₃ : 2*a+f+3*(2*d)=2*(a+3*d)+f := by omega
  exact free (2*a+f) (2*d) (by omega) (by omega) h₀
    (by rw [e₁]; exact h₁) (by rw [e₂]; exact h₂) (by rw [e₃]; exact h₃)

theorem split_count (s : Nat → Bool) :
    count s 0 45 = count (slice s 0) 0 23 + count (slice s 1) 0 22 := by
  simp [count,slice,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem fits_cell {s : Nat → Bool} {f w : Nat} (h : Fits (slice s f) (halfLength f) w)
    (i : Nat) (hi : i<45) (eq : i%2=f) : w.testBit (i/2)=s i := by
  have small : i/2<halfLength f := by unfold halfLength; split <;> omega
  rw [h (i/2),if_pos small]
  change s (2*(i/2)+f) = s i
  congr 1
  omega

theorem halfWord_congr {s t : Nat → Bool} {i n : Nat}
    (agree : ∀ j, i≤j → j<i+n → s j=t j) : halfWord s i n=halfWord t i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [halfWord,halfWord,agree i (by omega) (by omega),
      ih (i:=i+1) (fun j hj hk => agree j (by omega) (by omega))]

theorem solve_mode {s : Nat → Bool} (free : Free s 45) (f : Nat) (hf : f<2)
    (ok : audit f
      (family (halfLength f) (count (slice s f) 0 (halfLength f)))
      (family (halfLength (1-f)) (count (slice s (1-f)) 0 (halfLength (1-f))))=true) :
    halfWord s 0 45 ∈ catalogue := by
  obtain ⟨x,hx,fx⟩ := family_entry _ _ (slice_free free f hf)
  obtain ⟨y,hy,fy⟩ := family_entry _ _ (slice_free free (1-f) (by omega))
  have agree (i : Nat) (hi : i<45) : physical f x y i=s i := by
    unfold physical
    split
    · rename_i h
      exact fits_cell fx i hi h
    · rename_i h
      exact fits_cell fy i hi (by omega)
  have legal : Free (physical f x y) 45 := by
    intro a d pos within h₀ h₁ h₂ h₃
    exact free a d pos within
      ((agree a (by omega)).symm.trans h₀) ((agree (a+d) (by omega)).symm.trans h₁)
      ((agree (a+2*d) (by omega)).symm.trans h₂) ((agree (a+3*d) within).symm.trans h₃)
  have result := audit_sound hx hy legal ok
  have same : halfWord (physical f x y) 0 45 = halfWord s 0 45 :=
    halfWord_congr (fun i _ h => agree i (by omega))
  exact same ▸ result

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
private theorem high23 : (List.range' 15 9).all (fun k => (family 23 k).size == 0) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
private theorem high22 : (List.range' 14 9).all (fun k => (family 22 k).size == 0) = true := by
  decide +kernel

theorem cap {s : Nat → Bool} (free : Free s 45) (f : Nat) (hf : f<2) :
    count (slice s f) 0 (halfLength f) ≤ (if f=0 then 14 else 13) := by
  obtain ⟨w,⟨i,hi,_⟩,_⟩ := family_entry _ _ (slice_free free f hf)
  have room := count_room (slice s f) 0 (halfLength f)
  by_contra excess
  by_cases eq : f=0
  · subst f
    simp only [halfLength,if_pos rfl] at room hi
    have lower : 15≤count (slice s 0) 0 23 := by simpa [halfLength] using excess
    have member : count (slice s 0) 0 23 ∈ List.range' 15 9 :=
      List.mem_range'_1.mpr ⟨lower,by omega⟩
    have zero := beq_iff_eq.mp ((List.all_eq_true.mp high23) _ member)
    omega
  · have feq : f=1 := by omega
    subst f
    change count (slice s 1) 0 22 ≤ 22 at room
    change i < (family 22 (count (slice s 1) 0 22)).size at hi
    have lower : 14≤count (slice s 1) 0 22 := by simpa [halfLength] using excess
    have member : count (slice s 1) 0 22 ∈ List.range' 14 9 :=
      List.mem_range'_1.mpr ⟨lower,by omega⟩
    have zero := beq_iff_eq.mp ((List.all_eq_true.mp high22) _ member)
    omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem check10_13 : audit 1 (family 22 13) (family 23 10) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem check11_12 : audit 1 (family 22 12) (family 23 11) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem check12_11 : audit 0 (family 23 12) (family 22 11) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem check13_10 : audit 0 (family 23 13) (family 22 10) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem check14_9 : audit 0 (family 23 14) (family 22 9) = true := by
  decide +kernel

theorem coverage {s : Nat → Bool} (free : Free s 45) (population : count s 0 45 = 23) :
    halfWord s 0 45 ∈ catalogue := by
  have a := cap free 0 (by decide)
  have b := cap free 1 (by decide)
  change count (slice s 0) 0 23 ≤ 14 at a
  change count (slice s 1) 0 22 ≤ 13 at b
  have sum := (split_count s).symm.trans population
  have alternatives : count (slice s 0) 0 23=10 ∨ count (slice s 0) 0 23=11 ∨ count (slice s 0) 0 23=12 ∨ count (slice s 0) 0 23=13 ∨ count (slice s 0) 0 23=14 := by omega
  rcases alternatives with ha|ha|ha|ha|ha
  · have hb : count (slice s 1) 0 22=13 := by omega
    apply solve_mode free 1 (by decide)
    change audit 1 (family 22 (count (slice s 1) 0 22)) (family 23 (count (slice s 0) 0 23)) = true
    rw [ha,hb]
    exact check10_13
  · have hb : count (slice s 1) 0 22=12 := by omega
    apply solve_mode free 1 (by decide)
    change audit 1 (family 22 (count (slice s 1) 0 22)) (family 23 (count (slice s 0) 0 23)) = true
    rw [ha,hb]
    exact check11_12
  · have hb : count (slice s 1) 0 22=11 := by omega
    apply solve_mode free 0 (by decide)
    change audit 0 (family 23 (count (slice s 0) 0 23)) (family 22 (count (slice s 1) 0 22)) = true
    rw [ha,hb]
    exact check12_11
  · have hb : count (slice s 1) 0 22=10 := by omega
    apply solve_mode free 0 (by decide)
    change audit 0 (family 23 (count (slice s 0) 0 23)) (family 22 (count (slice s 1) 0 22)) = true
    rw [ha,hb]
    exact check13_10
  · have hb : count (slice s 1) 0 22=9 := by omega
    apply solve_mode free 0 (by decide)
    change audit 0 (family 23 (count (slice s 0) 0 23)) (family 22 (count (slice s 1) 0 22)) = true
    rw [ha,hb]
    exact check14_9

end OMA.Erdos142Coverage23

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1.H1 := by
  intro s free population
  exact OMA.Erdos142Coverage23.coverage free population
