import Std

namespace Erdos142Interval90.SparseMidpoint

def Free (s : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d, 0 < d → a + 3*d < n → s a = true → s (a+d) = true →
    s (a+2*d) = true → s (a+3*d) = true → False

def Known (s : Nat → Bool) (n word : Nat) : Prop :=
  ∀ i, word.testBit i = true → i < n ∧ s i = true

def aligned (w d : Nat) :=
  ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def clean (n w : Nat) : Bool :=
  (List.range' 1 ((n-1)/3)).all (fun d => aligned w d == 0)

theorem clean_of_known {n w : Nat} {s : Nat → Bool} (free : Free s n) (known : Known s n w) :
    clean n w = true := by
  apply List.all_eq_true.mpr
  intro d member
  have positive := (List.mem_range'_1.mp member).1
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  have shift (v j : Nat) : (v >>> j).testBit i = v.testBit (i+j) := by
    simp [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [aligned,Nat.testBit_and,shift,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := bad
  exact free i d (by omega) (known _ t).1 (known _ x).2 (known _ y).2
    (known _ z).2 (known _ t).2

theorem extend_known {s : Nat → Bool} {n w j : Nat}
    (known : Known s n w) (fits : j < n) (on : s j = true) : Known s n (w ||| 2^j) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | eq
  · exact known _ old
  · subst i
    exact ⟨fits,on⟩

def grow (w : Nat) : List Nat → Nat
  | [] => w
  | j :: js => grow (w ||| 2^j) js

private theorem grow_known {s : Nat → Bool} {n : Nat} (js : List Nat) (w : Nat)
    (known : Known s n w) (on : ∀ j ∈ js, j < n ∧ s j = true) : Known s n (grow w js) := by
  induction js generalizing w with
  | nil => exact known
  | cons j js ih =>
    have here := on j (by simp)
    exact ih _ (extend_known known here.1 here.2) (fun k hk => on k (by simp [hk]))

def conflict (n w : Nat) (sites : List Nat) : Bool :=
  sites.all (fun j => decide (j < n)) && !clean n (grow w sites)

private theorem missing {s : Nat → Bool} {n w : Nat} (free : Free s n)
    (known : Known s n w) (sites : List Nat) (bad : conflict n w sites = true) :
    ∃ j ∈ sites, s j = false := by
  obtain ⟨fits, absent⟩ := Bool.and_eq_true.mp bad
  by_contra h
  have on (j : Nat) (hj : j ∈ sites) : j < n ∧ s j = true := by
    refine ⟨of_decide_eq_true (List.all_eq_true.mp fits j hj), ?_⟩
    cases bit : s j with
    | false => exact False.elim (h ⟨j,hj,bit⟩)
    | true => rfl
  have pass := clean_of_known free (grow_known sites w known on)
  simp [pass] at absent

def permitted (mask : Nat) (off : List Nat) (j : Nat) : Bool :=
  mask.testBit j && decide (j ∉ off)

def budget (n mask limit : Nat) : List (List Nat) → List Nat → Bool
  | [], off => decide ((List.range n).countP (permitted mask off) ≤ limit)
  | g :: gs, off => g.all (fun j => budget n mask limit gs (j :: off))

private theorem count_mono {s t : Nat → Bool} (l : List Nat)
    (sub : ∀ i ∈ l, s i = true → t i = true) : l.countP s ≤ l.countP t := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have tail := ih (fun j h => sub j (List.mem_cons_of_mem _ h))
    have head := sub i (by simp)
    cases hs : s i <;> cases ht : t i <;> simp_all [List.countP_cons] <;> omega

private theorem budget_sound {s : Nat → Bool} {n mask limit : Nat}
    (may : ∀ j < n, s j = true → mask.testBit j = true)
    (gs : List (List Nat)) (off : List Nat)
    (absent : ∀ g ∈ gs, ∃ j ∈ g, s j = false) (already : ∀ j ∈ off, s j = false)
    (ok : budget n mask limit gs off = true) : (List.range n).countP s ≤ limit := by
  induction gs generalizing off with
  | nil =>
    apply Nat.le_trans (count_mono (t := permitted mask off) (List.range n) ?_) (of_decide_eq_true ok)
    intro j inside on
    have live := may j (List.mem_range.mp inside) on
    have keep : j ∉ off := fun h => Bool.noConfusion ((already j h).symm.trans on)
    simp [permitted, live, keep]
  | cons g gs ih =>
    obtain ⟨j, member, gone⟩ := absent g (by simp)
    apply ih (j :: off) (fun group h => absent group (by simp [h])) ?_
      (List.all_eq_true.mp ok j member)
    intro k hk
    rcases List.mem_cons.mp hk with eq | tail
    · simpa only [eq] using gone
    · exact already k tail

def cut (n w : Nat) (off : List Nat) (mask : Nat) : Bool :=
  (List.range n).all (fun j =>
    decide (j ∈ off) || !clean n (w ||| 2^j) || mask.testBit j)

private theorem cut_sound {s : Nat → Bool} {n w mask : Nat} {off : List Nat}
    (free : Free s n) (known : Known s n w) (gone : ∀ j ∈ off, s j = false)
    (checked : cut n w off mask = true) :
    ∀ j < n, s j = true → mask.testBit j = true := by
  intro j inside on
  have keep : j ∉ off := fun h => Bool.noConfusion ((gone j h).symm.trans on)
  have fits := clean_of_known free (extend_known known inside on)
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr inside)
  simpa [keep, fits] using h


private theorem split_site {j : Nat} (l : List Nat) (h : j ∈ l) :
    ∃ a b : List Nat, l = a ++ j :: b := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq | later
    · subst x
      exact ⟨[], xs, rfl⟩
    · obtain ⟨a,b,r⟩ := ih later
      exact ⟨x::a, b, by simp only [r, List.cons_append]⟩

def separate : List (List Nat) → Bool
  | [] => true
  | g :: gs => g.all (fun j => gs.all (fun t => decide (j ∉ t))) && separate gs

private theorem packed_count {s : Nat → Bool} (gs : List (List Nat)) (pool : List Nat)
    (inside : ∀ t ∈ gs, ∀ i ∈ t, i ∈ pool) (sep : separate gs = true)
    (absent : ∀ g ∈ gs, ∃ j ∈ g, s j = false) :
    pool.countP s + gs.length ≤ pool.length := by
  induction gs generalizing pool with
  | nil => simpa using List.countP_le_length (l := pool) (p := s)
  | cons g gs ih =>
    obtain ⟨different,rest⟩ := Bool.and_eq_true.mp sep
    obtain ⟨j,mem,bit⟩ := absent g (by simp)
    obtain ⟨a,b,decomp⟩ := split_site pool (inside g (by simp) j mem)
    have remaining (t : List Nat) (ht : t ∈ gs) (i : Nat) (hi : i ∈ t) : i ∈ a ++ b := by
      have excluded : j ∉ t := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp different j mem) t ht)
      have distinct : i ≠ j := fun e => excluded (e ▸ hi)
      have old := inside t (List.mem_cons_of_mem _ ht) i hi
      simpa only [decomp,List.mem_append,List.mem_cons,distinct,false_or] using old
    have smaller := ih (a++b) remaining rest (fun t ht => absent t (List.mem_cons_of_mem _ ht))
    simp only [decomp,List.length_append,List.length_cons,List.countP_append,List.countP_cons,bit] at smaller ⊢
    omega

private theorem filter_count {s p : Nat → Bool} (l : List Nat)
    (visible : ∀ i ∈ l, s i = true → p i = true) : (l.filter p).countP s = l.countP s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have tail := ih (fun j h => visible j (List.mem_cons_of_mem _ h))
    have head := visible i (by simp)
    cases hp : p i <;> cases hs : s i <;> simp_all [List.filter_cons,List.countP_cons]

def packed (n mask k : Nat) (gs : List (List Nat)) : Bool :=
  let pool := (List.range n).filter mask.testBit
  (separate gs && gs.all (fun g => g.all (fun j => decide (j ∈ pool)))) &&
    decide (pool.length ≤ k + gs.length)

theorem packed_sound {s : Nat → Bool} {n mask k : Nat} (gs : List (List Nat))
    (visible : ∀ j < n, s j = true → mask.testBit j = true)
    (absent : ∀ g ∈ gs, ∃ j ∈ g, s j = false) (checked : packed n mask k gs = true) :
    (List.range n).countP s ≤ k := by
  let pool := (List.range n).filter mask.testBit
  obtain ⟨facts,total⟩ := Bool.and_eq_true.mp checked
  obtain ⟨sep,within⟩ := Bool.and_eq_true.mp facts
  have holes := packed_count gs pool
    (fun g hg j hj => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp within g hg) j hj))
    sep absent
  have count : pool.countP s = (List.range n).countP s :=
    filter_count _ (fun j h => visible j (List.mem_range.mp h))
  have cap : pool.length ≤ k + gs.length := of_decide_eq_true total
  omega

inductive Cert where
  | hit (word : Nat)
  | cap (mask : Nat) (groups : List (List Nat))
  | fork (site : Nat) (absent present : Cert)

def check (n k : Nat) (words : List Nat) (w : Nat) (off : List Nat) : Cert → Bool
  | .hit word => decide (word ∈ words) && decide (word &&& w = word)
  | .cap mask groups => (cut n w off mask && groups.all (conflict n w)) &&
      packed n mask (k-1) groups
  | .fork j no yes => decide (j < n) &&
      (check n k words w (j::off) no && check n k words (w ||| 2^j) off yes)

theorem cover_of_check {s : Nat → Bool} {n k : Nat} {words : List Nat}
    (free : Free s n) (positive : 0 < k) (large : k ≤ (List.range n).countP s)
    (cert : Cert) (w : Nat) (off : List Nat) (known : Known s n w)
    (gone : ∀ j ∈ off, s j = false) (ok : check n k words w off cert = true) :
    ∃ word ∈ words, Known s n word := by
  induction cert generalizing w off with
  | hit word =>
    obtain ⟨member, covered⟩ := Bool.and_eq_true.mp ok
    refine ⟨word, of_decide_eq_true member, ?_⟩
    intro i bit
    have eq : word &&& w = word := of_decide_eq_true covered
    have site := congrArg (fun m : Nat => m.testBit i) eq
    exact known i (by simpa only [Nat.testBit_and, bit, Bool.true_and] using site)
  | cap mask groups =>
    obtain ⟨inputs, budgeted⟩ := Bool.and_eq_true.mp ok
    obtain ⟨cut_ok, blocked⟩ := Bool.and_eq_true.mp inputs
    have small := packed_sound groups (cut_sound free known gone cut_ok)
      (fun g h => missing free known g (List.all_eq_true.mp blocked g h)) budgeted
    omega
  | fork j no yes ih0 ih1 =>
    obtain ⟨inside, branches⟩ := Bool.and_eq_true.mp ok
    obtain ⟨left, right⟩ := Bool.and_eq_true.mp branches
    cases bit : s j with
    | false =>
      apply ih0 w (j::off) known ?_ left
      intro i h
      rcases List.mem_cons.mp h with eq | tail
      · simpa only [eq] using bit
      · exact gone i tail
    | true => exact ih1 _ off (extend_known known (of_decide_eq_true inside) bit) gone right

def words33 : List Nat := [7350354871, 7365648823, 7969628599, 7970144695, 7970144731, 7977791707]

def Closed (w : Nat) (off : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 33 → 19 ≤ (List.range 33).countP s →
    Known s 33 w → (∀ i ∈ off, s i = false) →
    ∃ word ∈ words33, Known s 33 word

theorem close_checked {w : Nat} {off : List Nat} (proof : Cert)
    (verified : check 33 19 words33 w off proof = true) : Closed w off := by
  intro s free enough known gone
  exact cover_of_check free (by decide) enough proof w off known gone verified

theorem close_fork {w j : Nat} {off : List Nat} (inside : j < 33)
    (lower : Closed w (j::off)) (upper : Closed (w ||| 2^j) off) : Closed w off := by
  intro s free enough known gone
  cases bit : s j with
  | false =>
    apply lower s free enough known
    intro i h
    rcases List.mem_cons.mp h with eq | tail
    · simpa only [eq] using bit
    · exact gone i tail
  | true => exact upper s free enough (extend_known known inside bit) gone


theorem bounded_on_mask {s : Nat → Bool} {n w mask k : Nat}
    (free : Free s n) (known : Known s n w) (checked : cut n w [] mask = true)
    (small : budget n mask k [] [] = true) : (List.range n).countP s ≤ k :=
  budget_sound (cut_sound free known (by simp) checked) [] [] (by simp) (by simp) small

theorem forced_on_mask {s : Nat → Bool} {n w mask k j : Nat}
    (free : Free s n) (known : Known s n w) (checked : cut n w [] mask = true)
    (large : k < (List.range n).countP s) (small : budget n mask k [] [j] = true) :
    s j = true := by
  cases bit : s j with
  | true => rfl
  | false =>
    have tooSmall := budget_sound (cut_sound free known (by simp) checked) [] [j]
      (by simp) (by simpa using bit) small
    omega

theorem count_split (s : Nat → Bool) (a b : Nat) :
    (List.range (a+b)).countP s = (List.range a).countP s +
      (List.range b).countP (fun j => s (a+j)) := by
  simp only [List.range_add, List.countP_append, List.countP_map, Function.comp_def]

theorem free_offset {s : Nat → Bool} {n : Nat} (free : Free s n) (a b : Nat)
    (fits : a+b ≤ n) : Free (fun j => s (a+j)) b := by
  intro i d pos bound x y z t
  exact free (a+i) d pos (by omega) x (by simpa only [Nat.add_assoc] using y)
    (by simpa only [Nat.add_assoc] using z) (by simpa only [Nat.add_assoc] using t)

theorem known_offset {s : Nat → Bool} {w a b n : Nat}
    (known : Known (fun j => s (a+j)) b w) (fits : a+b ≤ n) :
    Known s n (w <<< a) := by
  intro i bit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
  obtain ⟨lower, valid⟩ := bit
  obtain ⟨upper, on⟩ := known (i-a) valid
  have eq : a+(i-a) = i := by omega
  exact ⟨by omega, eq ▸ on⟩


def Refuted (w : Nat) (off : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → 39 ≤ (List.range 90).countP s →
    Known s 90 w → (∀ i ∈ off, s i = false) → False

theorem reject_checked {w : Nat} {off : List Nat} (proof : Cert)
    (checked : check 90 39 [] w off proof = true) : Refuted w off := by
  intro s free large known gone
  obtain ⟨v,member,_⟩ := cover_of_check free (by decide) large proof w off known gone checked
  simpa using member

theorem reject_fork {w j : Nat} {off : List Nat} (inside : j < 90)
    (lower : Refuted w (j::off)) (upper : Refuted (w ||| 2^j) off) : Refuted w off := by
  intro s free enough known gone
  cases bit : s j with
  | false =>
    apply lower s free enough known
    intro i h
    rcases List.mem_cons.mp h with eq | tail
    · simpa only [eq] using bit
    · exact gone i tail
  | true => exact upper s free enough (extend_known known inside bit) gone

theorem free_of_clean {n word : Nat} (ok : clean n word = true) : Free word.testBit n := by
  intro a d pos bound h0 h1 h2 h3
  have member : d ∈ List.range' 1 ((n-1)/3) := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have zero : aligned word d = 0 := beq_iff_eq.mp (List.all_eq_true.mp ok d member)
  have bits := congrArg (fun m : Nat => m.testBit a) zero
  simp only [aligned,Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit] at bits
  rw [Nat.add_comm d a,Nat.add_comm (2*d) a,Nat.add_comm (3*d) a,h0,h1,h2,h3] at bits
  contradiction

#print axioms free_of_clean
#print axioms packed_sound
#print axioms cover_of_check
#print axioms free_offset
#print axioms known_offset
#print axioms forced_on_mask
end Erdos142Interval90.SparseMidpoint
