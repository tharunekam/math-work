import Resolution

namespace Erdos142Interval90.ReflectedCover
open Erdos142Interval90.Resolution

abbrev Selection := Nat → Bool

def HasAP (s : Selection) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a+3*d < 90 ∧ s a = true ∧ s (a+d) = true ∧
    s (a+2*d) = true ∧ s (a+3*d) = true

def Obstructs (mask : Nat) : Prop :=
  ∀ s : Selection,
    (∀ i, i < 45 → mask.testBit i = true → s i = true ∨ s (89-i) = true) → HasAP s

structure Packet where
  mask : Nat
  rows : Array (Nat × Nat)
  links : Array (List Nat)

def rowAt (p : Packet) (i : Nat) := p.rows[i]?.getD (0,0)
def positions (r : Nat × Nat) := [r.1, r.1+r.2, r.1+2*r.2, r.1+3*r.2]
def foldSite (x : Nat) := if x < 45 then x else 89-x
def blocker (x : Nat) := if x < 45 then 2*x else 2*(89-x)+1
def selected (s : Selection) (x : Nat) : Prop :=
  s (blocker x / 2) ≠ decide (blocker x % 2 = 1)
def inputs (p : Packet) (i : Nat) : Clause := encode ((positions (rowAt p i)).map blocker)
def antecedents (p : Packet) (i : Nat) := p.links[i]?.getD []

def Ends (p : Packet) : Prop :=
  lookup p.rows.size (inputs p)
    (build p.rows.size (inputs p) (antecedents p) p.links.size)
    (p.rows.size + p.links.size - 1) = (0,0)

def located (p : Packet) (i : Nat) : Bool :=
  let r := rowAt p i
  decide (0 < r.2 ∧ r.1+3*r.2 < 90) &&
    (positions r).all (fun x => decide (x < 90 ∧ foldSite x < 45) && p.mask.testBit (foldSite x))

theorem forced_row (p : Packet) (ends : Ends p) (s : Selection) :
    ∃ i, i < p.rows.size ∧ ∀ x ∈ positions (rowAt p i), selected s x := by
  classical
  by_contra unavailable
  apply contradiction (v := s) (n := p.rows.size) (source := inputs p)
    (parents := antecedents p) (k := p.links.size) (j := p.rows.size+p.links.size-1) ?_ ends
  intro i hi
  have missing : ∃ x ∈ positions (rowAt p i),
      s (blocker x / 2) = decide (blocker x % 2 = 1) := by
    by_contra absent
    apply unavailable
    refine ⟨i, hi, ?_⟩
    intro x hx eq
    exact absent ⟨x,hx,eq⟩
  obtain ⟨x,hx,eq⟩ := missing
  exact encode_sat s (List.mem_map.mpr ⟨x,hx,rfl⟩) eq

private theorem transfer (s : Selection) {x : Nat} (inside : x < 90)
    (occupied : s (foldSite x) = true ∨ s (89-foldSite x) = true) (sel : selected s x) :
    s x = true := by
  unfold selected at sel
  by_cases lo : x < 45
  · have k : blocker x / 2 = x ∧ blocker x % 2 = 0 := by
      simp only [blocker,if_pos lo]
      omega
    rw [k.1,k.2] at sel
    cases h : s x <;> simp_all
  · have k : blocker x / 2 = 89-x ∧ blocker x % 2 = 1 := by
      simp only [blocker,if_neg lo]
      omega
    rw [k.1,k.2] at sel
    have inv : 89-(89-x) = x := by omega
    simp only [foldSite,if_neg lo,inv] at occupied
    cases h : s (89-x) <;> simp_all

theorem obstruction (p : Packet) (ends : Ends p)
    (geometry : ∀ i : Fin p.rows.size, located p i.val = true) : Obstructs p.mask := by
  intro s hit
  obtain ⟨i, hi, marked⟩ := forced_row p ends s
  have checked : (0 < (rowAt p i).2 ∧ (rowAt p i).1+3*(rowAt p i).2 < 90) ∧
      (positions (rowAt p i)).all (fun x => decide (x < 90 ∧ foldSite x < 45) &&
        p.mask.testBit (foldSite x)) = true := by
    simpa [located, Bool.and_eq_true] using geometry ⟨i,hi⟩
  have physical : ∀ x ∈ positions (rowAt p i), s x = true := by
    intro x hx
    have yes := List.all_eq_true.mp checked.2 x hx
    have facts : (x < 90 ∧ foldSite x < 45) ∧ p.mask.testBit (foldSite x) = true := by
      simpa [Bool.and_eq_true] using yes
    exact transfer s facts.1.1 (hit _ facts.1.2 facts.2) (marked x hx)
  exact ⟨(rowAt p i).1,(rowAt p i).2,checked.1.1,checked.1.2,
    physical _ (by simp [positions]),physical _ (by simp [positions]),
    physical _ (by simp [positions]),physical _ (by simp [positions])⟩

def Avoids (m a b c d : Nat) : Bool :=
  !(m.testBit a || m.testBit b || m.testBit c || m.testBit d)

def ValidChoice (masks : Array Nat) (k a b c d : Nat) : Bool :=
  decide (k < masks.size) && Avoids (masks[k]?.getD 0) a b c d

def CoverageAt (masks : Array Nat) (d : Nat) : Prop :=
  ∀ a b c : Fin d, a.val < b.val → b.val < c.val → ∃ k, ValidChoice masks k a.val b.val c.val d = true

def Before (P : Nat → Prop) (n : Nat) : Prop := ∀ i, i < n → P i

theorem before_zero (P : Nat → Prop) : Before P 0 := by
  intro i hi
  omega

theorem before_succ {P : Nat → Prop} {n : Nat} (prev : Before P n) (next : P n) :
    Before P (n+1) := by
  intro i hi
  by_cases e : i = n
  · simpa [e] using next
  · exact prev i (by omega)

theorem physical_four {masks : Array Nat}
    (sound : Before (fun k => Obstructs (masks[k]?.getD 0)) masks.size)
    (cover : Before (CoverageAt masks) 45) {a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (room : d < 45) (s : Selection)
    (occupied : ∀ i, i < 45 → i ≠ a → i ≠ b → i ≠ c → i ≠ d →
      s i = true ∨ s (89-i) = true) : HasAP s := by
  obtain ⟨k, valid⟩ := cover d room ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,cd⟩ ab bc
  have h : k < masks.size ∧ ((masks[k]?.getD 0).testBit a = false ∧
      (masks[k]?.getD 0).testBit b = false ∧ (masks[k]?.getD 0).testBit c = false ∧
      (masks[k]?.getD 0).testBit d = false) := by
    simpa [ValidChoice,Avoids,Bool.and_eq_true, and_assoc] using valid
  apply sound k h.1 s
  intro i hi hbit
  apply occupied i hi <;> intro eq <;> subst i <;> simp_all

#print axioms obstruction
#print axioms physical_four
end Erdos142Interval90.ReflectedCover
