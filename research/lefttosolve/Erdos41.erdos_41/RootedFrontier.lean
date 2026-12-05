module

public import PrefixTransplant
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace Erdos41.RootedFrontier
open PrefixTransplant

def mark : List Nat → Nat
  | [] => 0
  | y :: ys => 2^y ||| mark ys

private theorem marked (xs : List Nat) (x : Nat) : (mark xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons y ys ih =>
    simp only [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def lowerMask : List Nat → Nat
  | [] => 0
  | y :: _ => 2^(y+1)-1

def covered (block : List Nat → Nat) (cap : Nat) (r kids : List Nat) : Bool :=
  let all := 2^(cap+1)-1
  (all &&& (lowerMask r ||| block r ||| mark kids)) == all

private theorem child (block : List Nat → Nat) (cap : Nat) (r kids : List Nat) (x : Nat)
    (h : covered block cap r kids = true) (hcap : x ≤ cap) (above : ∀ a ∈ r, a < x)
    (hb : (block r).testBit x = false) : x ∈ kids := by
  have hlo : (lowerMask r).testBit x = false := by
    cases r with
    | nil => simp [lowerMask]
    | cons y ys =>
      have hy := above y (by simp)
      simp [lowerMask, show ¬ x < y+1 by omega]
  apply (marked kids x).mp
  unfold covered at h
  have he := congrArg (fun m : Nat => m.testBit x) (beq_iff_eq.mp h)
  simpa [show x < cap+1 by omega, hlo, hb] using he

def layerOK (block : List Nat → Nat) (cap : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | r::rs, k::ks => covered block cap r k && layerOK block cap rs ks
  | _, _ => false

def advance : List (List Nat) → List (List Nat) → List (List Nat)
  | r::rs, k::ks => k.map (fun x => x::r) ++ advance rs ks
  | _, _ => []

private theorem present (block : List Nat → Nat) (cap : Nat) (rows ks : List (List Nat))
    (r : List Nat) (x : Nat) (h : layerOK block cap rows ks = true) (hr : r ∈ rows)
    (hcap : x ≤ cap) (above : ∀ a ∈ r, a < x) (hb : (block r).testBit x = false) :
    x::r ∈ advance rows ks := by
  induction rows generalizing ks with
  | nil => simp at hr
  | cons s ss ih =>
    cases ks with
    | nil => simp [layerOK] at h
    | cons k ks =>
      obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hr with he|hr
      · subst s
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, child _ _ _ _ _ hc hcap above hb, rfl⟩)
      · exact List.mem_append_right _ (ih ks ht hr)

def run (block : List Nat → Nat) (deadline : Nat → Nat) (depth : Nat)
    (rows : List (List Nat)) : List (List (List Nat)) → Bool
  | [] => rows.isEmpty
  | k::ks => layerOK block (deadline (depth+1)) rows k &&
      run block deadline (depth+1) (advance rows k) ks

/-- The stored prefix is ordered with its most recent entry first. -/
def Follows (deadline : Nat → Nat) (depth : Nat) (r : List Nat) : List Nat → Prop
  | [] => True
  | x::xs => (∀ a ∈ r, a < x) ∧ x ≤ deadline (depth+1) ∧ Follows deadline (depth+1) (x::r) xs

/-- Complete layer coverage and an empty terminal frontier rule out every supported tail. -/
theorem refutes {P : Nat → Prop} (block : List Nat → Nat)
    (sound : ∀ r, Supported P r → ∀ x, x ∉ r → (block r).testBit x = true → ¬ P x)
    (deadline : Nat → Nat) (book : List (List (List Nat))) (depth : Nat)
    (rows : List (List Nat)) (r xs : List Nat) (checks : run block deadline depth rows book = true)
    (hr : r ∈ rows) (hold : Supported P r) (hxs : Supported P xs)
    (hlen : xs.length = book.length) (hfit : Follows deadline depth r xs) : False := by
  induction book generalizing depth rows r xs with
  | nil =>
    cases rows <;> simp_all [run]
  | cons k ks ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨above,hcap,hfit'⟩ := hfit
      have hx := hxs x (by simp)
      have hnew : x ∉ r := fun h => Nat.lt_irrefl _ (above x h)
      have hb : (block r).testBit x = false := by
        cases hb' : (block r).testBit x with
        | false => rfl
        | true => exact (sound r hold x hnew hb' hx).elim
      apply ih (depth+1) (advance rows k) (x::r) xs ht (present _ _ _ _ _ _ hc hr hcap above hb)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hx
        · exact hold _ ha
      · exact fun a ha => hxs _ (List.mem_cons_of_mem _ ha)
      · simpa using hlen
      · exact hfit'

end Erdos41.RootedFrontier
#print axioms Erdos41.RootedFrontier.refutes
