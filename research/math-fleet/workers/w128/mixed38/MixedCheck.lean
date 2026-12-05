import PackingCheck

/-! The packing argument is adapted from the worker's PackingCheck.lean. A
progression can force a hole in a window even when some of its already-selected
terms are outside that window. -/
namespace FourTermInterval.Mixed38

open Packing

inductive Which where
  | left | core | right
  deriving DecidableEq

def start : Which → Nat | .left => 0 | .core => 6 | .right => 6
def width : Which → Nat | .left => 32 | .core => 26 | .right => 32
def required : Which → Nat | .left => 18 | .core => 15 | .right => 18

def inside (w : Which) (i : Nat) : Bool :=
  decide (start w ≤ i ∧ i < start w + width w)

def knownHoles (w : Which) (no : List Nat) : List Nat := no.filter (inside w)

def checkPacking (w : Which) (yes no : List Nat) (rows : List (Nat × Nat)) : Bool :=
  let holes := knownHoles w no
  let gs := groups yes holes rows
  decide (width w < required w + holes.length + rows.length) &&
  rows.all (valid 38) && gs.flatten.all (inside w) && decide gs.flatten.Nodup

inductive Cert where
  | split (i : Nat) (on off : Cert)
  | conflict (a d : Nat)
  | pack (w : Which) (rows : List (Nat × Nat))

def check : Cert → List Nat → List Nat → Bool
  | .split i on off, yes, no => check on (i::yes) no && check off yes (i::no)
  | .conflict a d, yes, _ => valid 38 (a,d) && (terms a d).all yes.contains
  | .pack w rs, yes, no => checkPacking w yes no rs

def Branch (yes no : List Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 38 → (∀ w, required w ≤ count s (start w) (width w)) →
    (∀ x ∈ yes, s x = true) → (∀ x ∈ no, s x = false) → False

theorem split {yes no : List Nat} (i : Nat) (on : Branch (i::yes) no)
    (off : Branch yes (i::no)) : Branch yes no := by
  intro s free counts hy hn
  cases e : s i with
  | true => exact on s free counts (by simpa [e] using hy) hn
  | false => exact off s free counts hy (by simpa [e] using hn)

private theorem holes_and_count (s : Nat → Bool) (i n : Nat) :
    count s i n + ((List.range' i n).filter (!s ·)).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := ih (i+1)
    cases e : s i <;> simp [count, List.range'_succ, e] <;> omega

private theorem choose_holes (good : Nat → Prop) (gs : List (List Nat))
    (distinct : gs.flatten.Nodup) (each : ∀ g ∈ gs, ∃ x ∈ g, good x) :
    ∃ xs : List Nat, xs.length = gs.length ∧ xs.Nodup ∧
      ∀ x ∈ xs, x ∈ gs.flatten ∧ good x := by
  induction gs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨x, hx, hg⟩ := each g (by simp)
    obtain ⟨_, htail, hdis⟩ := List.nodup_append.mp distinct
    obtain ⟨xs, hlen, hnodup, hmem⟩ :=
      ih htail (fun g' hm => each g' (List.mem_cons_of_mem _ hm))
    refine ⟨x :: xs, by simp [hlen], List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
    · intro h
      exact hdis x hx x (hmem x h).1 rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨List.mem_append_left _ hx, hg⟩
      · exact ⟨List.mem_append_right _ (hmem y hm).1, (hmem y hm).2⟩

private theorem missing_term {s : Nat → Bool} {n a d : Nat} (free : Free s n)
    (h : valid n (a,d) = true) : ∃ x ∈ terms a d, x < n ∧ s x = false := by
  obtain ⟨hd, hl⟩ : 0 < d ∧ a+3*d < n := of_decide_eq_true h
  cases e0 : s a with
  | false => exact ⟨a, by simp [terms], by omega, e0⟩
  | true =>
    cases e1 : s (a+d) with
    | false => exact ⟨a+d, by simp [terms], by omega, e1⟩
    | true =>
      cases e2 : s (a+2*d) with
      | false => exact ⟨a+2*d, by simp [terms], by omega, e2⟩
      | true =>
        cases e3 : s (a+3*d) with
        | false => exact ⟨a+3*d, by simp [terms], hl, e3⟩
        | true => exact False.elim (free a d hd hl e0 e1 e2 e3)


theorem sound (t : Cert) (yes no : List Nat) (h : check t yes no = true) : Branch yes no := by
  induction t generalizing yes no with
  | split i on off ion ioff =>
    simp only [check, Bool.and_eq_true] at h
    exact split i (ion _ _ h.1) (ioff _ _ h.2)
  | conflict a d =>
    intro s free _ hy _
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨x, hm, _, hx⟩ := missing_term free h.1
    exact Bool.noConfusion ((hy x (List.contains_iff_mem.mp (List.all_eq_true.mp h.2 x hm))).symm.trans hx)
  | pack w rows =>
    intro s free counts hy hn
    simp only [check, checkPacking, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨size, hv⟩, hi⟩, nd⟩ := h
    let holes := knownHoles w no
    have each : ∀ g ∈ groups yes holes rows, ∃ x ∈ g, s x = false := by
      intro g hg
      rcases List.mem_append.mp hg with left | right
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp left
        exact ⟨x, by simp, hn x (List.mem_filter.mp hx).1⟩
      · obtain ⟨⟨a,d⟩, hm, rfl⟩ := List.mem_map.mp right
        obtain ⟨x, hx, _, falseBit⟩ := missing_term free (List.all_eq_true.mp hv (a,d) hm)
        have off : x ∉ yes := fun hm => Bool.noConfusion ((hy x hm).symm.trans falseBit)
        exact ⟨x, by simpa [off] using hx, falseBit⟩
    obtain ⟨xs,hlen,hnd,hm⟩ := choose_holes (fun x => s x = false) (groups yes holes rows) nd each
    have sub : xs ⊆ (List.range' (start w) (width w)).filter (!s ·) := by
      intro x hx
      obtain ⟨hflat, hfalse⟩ := hm x hx
      have insideX := of_decide_eq_true (List.all_eq_true.mp hi x hflat)
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr insideX, by simp [hfalse]⟩
    have le := hnd.length_le_of_subset sub
    have total := holes_and_count s (start w) (width w)
    have hlo := counts w
    simp only [groups, List.length_append, List.length_map] at hlen
    change width w < required w + holes.length + rows.length at size
    omega

#print axioms sound
end FourTermInterval.Mixed38
