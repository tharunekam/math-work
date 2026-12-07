import OuterTail14

namespace FourTermInterval.NearHypergraph
open FourTermInterval.Extrema
open FourTermInterval.OuterTwenty (count_sub same_masks)

def Avoids (s : Nat → Bool) (w : Nat) : Prop :=
  ∃ i, i < 22 ∧ w.testBit i = true ∧ s i = false

def Fits (w : Nat) (p : Nat → Bool) : Bool := decide
  (∀ i : Fin 22, w.testBit i.val = true → p i.val = true)

private theorem fits_at {w : Nat} {p : Nat → Bool} (ok : Fits w p = true)
    (j : Nat) (inside : j < 22) (bit : w.testBit j = true) : p j = true :=
  (of_decide_eq_true (show decide (∀ i : Fin 22, w.testBit i.val = true → p i.val = true) = true from ok))
    ⟨j,inside⟩ bit

def remove (live : Nat → Bool) (w i : Nat) : Bool := live i && !(w.testBit i)
def emptyAt (s live : Nat → Bool) (i : Nat) : Bool := live i && !(s i)

def validPack (edge : Nat → Nat) (on : Nat) (live : Nat → Bool) : List Nat → Bool
  | [] => true
  | i::is => Fits (edge i) (fun j => on.testBit j || live j) &&
      validPack edge on (remove live (edge i)) is

private theorem pack_sound {s : Nat → Bool} {edge : Nat → Nat} (excluded : ∀ i, Avoids s (edge i))
    (on : Nat) (held : ∀ i, on.testBit i = true → s i = true) (rows : List Nat)
    (live : Nat → Bool) (ok : validPack edge on live rows = true) :
    rows.length ≤ count (emptyAt s live) 0 22 := by
  induction rows generalizing live with
  | nil => exact Nat.zero_le _
  | cons i rows ih =>
    have both := Bool.and_eq_true_iff.mp ok
    obtain ⟨j,hj,bit,off⟩ := excluded i
    have available : live j = true := by
      rcases Bool.or_eq_true.mp (fits_at both.1 j hj bit) with yes | yes
      · exact False.elim (Bool.noConfusion (off.symm.trans (held j yes)))
      · exact yes
    have below := ih (remove live (edge i)) both.2
    have sub (k : Nat) (_ : 0 ≤ k) (_ : k < 0+22) (h : emptyAt s (remove live (edge i)) k = true) :
        emptyAt s live k = true := by
      obtain ⟨liveNow,empty⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp liveNow).1,empty⟩
    have le := count_sub 0 22 sub
    have strict : count (emptyAt s (remove live (edge i))) 0 22 < count (emptyAt s live) 0 22 := by
      by_contra! reverse
      have eq := same_masks 0 22 sub (Nat.le_antisymm le reverse)
      have atBit := congrArg (fun w : Nat => w.testBit j) eq
      have opposite : false = true := by
        simpa only [mask_testBit _ 0 22 j hj,Nat.zero_add,emptyAt,remove,available,bit,off] using atBit
      exact Bool.noConfusion opposite
    simp only [List.length_cons]
    omega

private theorem count_complement (s live : Nat → Bool) (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → live i = true) :
    count s a n + count (emptyAt s live) a n = count live a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest := ih (a+1) (fun i lo hi h => sub i (by omega) (by omega) h)
    have atHead := sub a (by omega) (by omega)
    cases hs : s a <;> cases hl : live a <;> simp [count,emptyAt,hs,hl] at atHead ⊢ <;> omega

inductive Tree
  | blocked (row : Nat)
  | unit (row site : Nat) (subtree : Tree)
  | packed (rows : List Nat)
  | split (site : Nat) (omitted chosen : Tree)

def check (edge : Nat → Nat) (limit on off : Nat) : Tree → Bool
  | .blocked i => Fits (edge i) on.testBit
  | .unit i j t => decide (j < 22) && Fits (edge i) (fun v => on.testBit v || decide (v=j)) &&
      check edge limit on (off ||| 2^j) t
  | .packed rows => validPack edge on (fun i => !(off.testBit i)) rows &&
      decide (count (fun i => !(off.testBit i)) 0 22 ≤ limit+rows.length)
  | .split j no yes => decide (j < 22) && check edge limit on (off ||| 2^j) no &&
      check edge limit (on ||| 2^j) off yes

private theorem extend {s : Nat → Bool} {w j : Nat} {b : Bool}
    (old : ∀ i, w.testBit i = true → s i = b) (new : s j = b) :
    ∀ i, (w ||| 2^j).testBit i = true → s i = b := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with h | h
  · exact old i h
  · subst i
    exact new

theorem sound {s : Nat → Bool} (edge : Nat → Nat) (excluded : ∀ i, Avoids s (edge i))
    (t : Tree) (limit on off : Nat)
    (held : ∀ i, on.testBit i = true → s i = true)
    (missing : ∀ i, off.testBit i = true → s i = false)
    (ok : check edge limit on off t = true) : count s 0 22 ≤ limit := by
  induction t generalizing on off with
  | blocked i =>
    obtain ⟨j,inside,bit,absent⟩ := excluded i
    exact False.elim (Bool.noConfusion (absent.symm.trans (held j (fits_at ok j inside bit))))
  | unit i j t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨v,inside,bit,absent⟩ := excluded i
    have forced : s j = false := by
      rcases Bool.or_eq_true.mp (fits_at ok.1.2 v inside bit) with h | h
      · exact False.elim (Bool.noConfusion (absent.symm.trans (held v h)))
      · have same : v = j := of_decide_eq_true h
        simpa only [←same] using absent
    exact ih on (off ||| 2^j) held (extend missing forced) ok.2
  | packed rows =>
    have both := Bool.and_eq_true_iff.mp ok
    have omitted := pack_sound excluded on held rows _ both.1
    have cap : count (fun i => !(off.testBit i)) 0 22 ≤ limit+rows.length := of_decide_eq_true both.2
    have total := count_complement s (fun i => !(off.testBit i)) 0 22
      (fun i _ _ yes => by
        cases h : off.testBit i with
        | false => rfl
        | true => exact False.elim (Bool.noConfusion (yes.symm.trans (missing i h))))
    omega
  | split j no yes ih0 ih1 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases b : s j with
    | false => exact ih0 on (off ||| 2^j) held (extend missing b) ok.1.2
    | true => exact ih1 (on ||| 2^j) off (extend held b) missing ok.2

theorem root {s : Nat → Bool} (edge : Nat → Nat) (excluded : ∀ i, Avoids s (edge i))
    (t : Tree) (limit : Nat) (cert : check edge limit 0 0 t = true) : count s 0 22 ≤ limit :=
  sound edge excluded t limit 0 0 (by simp) (by simp) cert

def Claim (edge : Nat → Nat) (limit on off : Nat) : Prop := ∀ s : Nat → Bool,
  (∀ i, Avoids s (edge i)) → (∀ i, on.testBit i = true → s i = true) →
  (∀ i, off.testBit i = true → s i = false) → count s 0 22 ≤ limit

theorem checked_claim (edge : Nat → Nat) (t : Tree) (limit on off : Nat)
    (ok : check edge limit on off t = true) : Claim edge limit on off :=
  fun _ excluded held absent => sound edge excluded t limit on off held absent ok

theorem split_claim {edge : Nat → Nat} {limit on off j : Nat}
    (no : Claim edge limit on (off ||| 2^j)) (yes : Claim edge limit (on ||| 2^j) off) :
    Claim edge limit on off := by
  intro s excluded held absent
  cases h : s j with
  | false => exact no s excluded held (extend absent h)
  | true => exact yes s excluded (extend held h) absent

theorem unit_claim {edge : Nat → Nat} {limit on off i j : Nat}
    (fits : Fits (edge i) (fun v => on.testBit v || decide (v=j)) = true)
    (next : Claim edge limit on (off ||| 2^j)) : Claim edge limit on off := by
  intro s excluded held missing
  obtain ⟨v,inside,bit,absent⟩ := excluded i
  have forced : s j = false := by
    rcases Bool.or_eq_true.mp (fits_at fits v inside bit) with h | h
    · exact False.elim (Bool.noConfusion (absent.symm.trans (held v h)))
    · exact (of_decide_eq_true h : v=j) ▸ absent
  exact next s excluded held (extend missing forced)

#print axioms sound
#print axioms root
end FourTermInterval.NearHypergraph
