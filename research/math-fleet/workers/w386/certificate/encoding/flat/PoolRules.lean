import FiniteRules

namespace W386Sweep
open W93Rup

def encode (r : List Nat) := r.foldr (fun l b => (1 <<< l) ||| b) 0
def Holds (p : Nat → Prop) (c : Nat) := ∃ l, c.testBit l = true ∧ p l
def free (c f : Nat) := c ^^^ (c &&& f)

theorem bit_free (c f j : Nat) :
    (free c f).testBit j = (c.testBit j && !(f.testBit j)) := by
  simp only [free,Nat.testBit_xor,Nat.testBit_and]
  cases c.testBit j <;> cases f.testBit j <;> rfl

theorem bit_encode (ls : List Nat) (j : Nat) :
    (encode ls).testBit j = true ↔ j ∈ ls := by
  induction ls with
  | nil => simp [encode]
  | cons l t ih =>
    rw [List.mem_cons]
    change ((1 <<< l) ||| encode t).testBit j = true ↔ j = l ∨ j ∈ t
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    exact or_congr (eq_comm) Iff.rfl

theorem free_holds {p : Nat → Prop} {c f : Nat}
    (hc : Holds p c) (hf : Compatible p f) : Holds p (free c f) := by
  obtain ⟨l,hl,hp⟩ := hc
  have hn : f.testBit l = false := by
    cases e : f.testBit l with
    | false => rfl
    | true => exact False.elim (hf l e hp)
  exact ⟨l,by simp [bit_free,hl,hn],hp⟩

theorem singleton_holds {p : Nat → Prop} {m j : Nat}
    (h : Holds p m) (e : m = 1 <<< j) : p j := by
  obtain ⟨l,hl,hp⟩ := h
  have eq : j = l := by simpa [e,Nat.one_shiftLeft,Nat.testBit_two_pow] using hl
  exact eq.symm ▸ hp

def opp (l : Nat) := if l % 2 = 0 then l+1 else l-1

def pass : List Nat → Nat → List Nat → Option (Nat × List Nat)
  | [], f, rest => some (f,rest)
  | c::cs, f, rest =>
    let m := free c f
    if m=0 then none else
    let j := m.log2
    if m = 1 <<< j then pass cs (mark f (opp j)) rest
    else pass cs f (c::rest)

def inv (p : Nat → Prop) (f : Nat) (cs : List Nat) := Compatible p f ∧ ∀ c ∈ cs, Holds p c

theorem pass_sound {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (cs : List Nat) (f : Nat) (rest : List Nat) (h : inv p f rest)
    (hc : ∀ c ∈ cs, Holds p c) :
    match pass cs f rest with
    | none => False
    | some (f',xs) => inv p f' xs := by
  induction cs generalizing f rest with
  | nil => exact h
  | cons c t ih =>
    have cur := free_holds (hc c (List.mem_cons_self ..)) h.1
    have tail : ∀ a ∈ t, Holds p a := fun a ha => hc a (by simp [ha])
    by_cases hz : free c f = 0
    · obtain ⟨l,hm,_⟩ := cur
      simp [hz] at hm
    · by_cases hs : free c f = 1 <<< (free c f).log2
      · simpa only [pass,if_neg hz,if_pos hs] using
          ih (mark f (opp (free c f).log2)) rest
            ⟨compatible_mark h.1 (hop _ (singleton_holds cur hs)),h.2⟩ tail
      · have remain : ∀ a ∈ c::rest, Holds p a := by
          intro a ha
          rcases List.mem_cons.mp ha with h' | h'
          · exact h' ▸ hc c (by simp)
          · exact h.2 a h'
        simpa only [pass,if_neg hz,if_neg hs] using ih f (c::rest) ⟨h.1,remain⟩ tail

def scan : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, xs, f =>
    match pass xs f [] with
    | none => true
    | some (g,ys) => scan k ys g

theorem scan_sound {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (k : Nat) (xs : List Nat) (f : Nat) (hf : Compatible p f)
    (hc : ∀ c ∈ xs, Holds p c) (ok : scan k xs f = true) : False := by
  induction k generalizing xs f with
  | zero => simp [scan] at ok
  | succ k ih =>
    have q := pass_sound hop xs f [] ⟨hf,by simp⟩ hc
    cases e : pass xs f [] with
    | none => rw [e] at q
              exact q
    | some a =>
      obtain ⟨g,ys⟩ := a
      rw [e] at q
      exact ih ys g q.1 q.2 (by simpa only [scan,e] using ok)

theorem consequence {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (k : Nat) (xs : List Nat) (claim : Nat)
    (hc : ∀ c ∈ xs, Holds p c) (ok : scan k xs claim = true) : Holds p claim := by
  apply Classical.byContradiction
  intro hn
  apply scan_sound hop k xs claim _ hc ok
  exact fun j hj hp => hn ⟨j,hj,hp⟩
end W386Sweep
#print axioms W386Sweep.consequence
