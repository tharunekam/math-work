module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Lemmas
import Init.RCases
import Init.Omega

@[expose] public section
namespace A154258.Bits.Multiplicity

def ascendingFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b::bs => decide (a<b) && ascendingFrom b bs

def ascending : List Nat → Bool
  | [] => true
  | a::xs => ascendingFrom a xs

theorem ascendingFrom_sound (a : Nat) (xs : List Nat) (h : ascendingFrom a xs=true) :
    (∀ v∈xs, a<v) ∧ xs.Nodup := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [ascendingFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hab,hbs⟩ := h
    obtain ⟨later,nd⟩ := ih b hbs
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | ht
      · exact hab
      · exact Nat.lt_trans hab (later _ ht)
    · apply List.nodup_cons.mpr
      exact ⟨fun mem => (Nat.lt_irrefl b) (later b mem),nd⟩

theorem nodup_of_ascending (xs : List Nat) (h : ascending xs=true) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons a tail =>
    obtain ⟨gt,nd⟩ := ascendingFrom_sound a tail h
    exact List.nodup_cons.mpr ⟨fun mem => (Nat.lt_irrefl a) (gt a mem),nd⟩

end A154258.Bits.Multiplicity
#print axioms A154258.Bits.Multiplicity.nodup_of_ascending
