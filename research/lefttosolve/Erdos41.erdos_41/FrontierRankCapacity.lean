module
prelude
public import Init
public import FrontierCandidates

@[expose] public section
namespace Erdos41.FrontierRankCapacity
open PrefixTransplant RootedFrontier

/-- Membership in the exact one-copy and two-copy pool at a fixed old row. -/
def openAt (row : List Nat) (x : Nat) : Bool :=
  (row.all fun a => decide (a<x)) &&
  !(FrontierBitset.blocked row).testBit x &&
  !(FrontierExactBitset.twiceMask row).testBit (2*x)

def pool (row : List Nat) (cap : Nat) : List Nat :=
  (List.range (cap+1)).filter (openAt row)

theorem later (deadline : Nat → Nat) (depth : Nat) (row tail : List Nat)
    (fit : Follows deadline depth row tail) :
    (∀a∈row,∀x∈tail,a<x) ∧ tail.Pairwise (· < ·) := by
  induction tail generalizing depth row with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨above,_,next⟩ := fit
    obtain ⟨rest,ordered⟩ := ih (depth+1) (x::row) next
    constructor
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact above a ha
      · exact rest a (List.mem_cons_of_mem _ ha) b hb
    · exact List.pairwise_cons.mpr ⟨rest x (by simp),ordered⟩

theorem take_cap (deadline : Nat → Nat) (mono : ∀i j,i≤j → deadline i≤deadline j)
    (depth : Nat) (row tail : List Nat) (fit : Follows deadline depth row tail) (j x : Nat)
    (hx : x∈tail.take j) : x≤deadline (depth+j) := by
  induction tail generalizing depth row j with
  | nil => simp at hx
  | cons z zs ih =>
    cases j with
    | zero => simp at hx
    | succ j =>
      obtain ⟨_,cap,rest⟩ := fit
      change x∈z::zs.take j at hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact Nat.le_trans cap (mono _ _ (by omega))
      · have h := ih (depth+1) (z::row) rest j ht
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem open_of_supported {P : Nat → Prop} (B3 : B3 P) (row : List Nat)
    (old : Supported P row) (x : Nat) (hx : P x) (above : ∀a∈row,a<x) :
    openAt row x=true := by
  have fresh : x∉row := fun h => Nat.lt_irrefl _ (above _ h)
  have one : (FrontierBitset.blocked row).testBit x=false := by
    cases hb : (FrontierBitset.blocked row).testBit x with
    | false => rfl
    | true => exact False.elim (FrontierBitset.blocked_excludes B3 row old x fresh hb hx)
  have two : (FrontierExactBitset.twiceMask row).testBit (2*x)=false := by
    cases hb : (FrontierExactBitset.twiceMask row).testBit (2*x) with
    | false => rfl
    | true => exact False.elim (FrontierExactBitset.twice_excludes B3 row old x fresh hb hx)
  have above' : (row.all fun a => decide (a<x))=true :=
    List.all_eq_true.mpr fun a ha => decide_eq_true (above a ha)
  simp [openAt,above',one,two]

theorem take_subset_pool {P : Nat → Prop} (B3 : B3 P)
    (deadline : Nat → Nat) (mono : ∀i j,i≤j → deadline i≤deadline j)
    (depth : Nat) (row tail : List Nat) (old : Supported P row) (new : Supported P tail)
    (fit : Follows deadline depth row tail) (j : Nat) :
    tail.take j ⊆ pool row (deadline (depth+j)) := by
  have state := later deadline depth row tail fit
  intro x hx
  have hmem := List.mem_of_mem_take hx
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (take_cap deadline mono depth row tail fit j x hx)),
    open_of_supported B3 row old x (new x hmem) (fun a ha => state.1 a ha x hmem)⟩

/-- The first j future entries must all be individually admissible already
at the common old row and must already lie below the j-th deadline. Thus a
deficit at ANY intermediate rank refutes the whole tree immediately. -/
theorem necessary {P : Nat → Prop} (B3 : B3 P)
    (deadline : Nat → Nat) (mono : ∀i j,i≤j → deadline i≤deadline j)
    (depth : Nat) (row tail : List Nat) (old : Supported P row) (new : Supported P tail)
    (fit : Follows deadline depth row tail) (j : Nat) (length : j≤tail.length) :
    j≤(pool row (deadline (depth+j))).length := by
  have state := later deadline depth row tail fit
  have distinct : (tail.take j).Nodup :=
    state.2.take.imp (fun {x y} h => Nat.ne_of_lt h)
  have h := distinct.length_le_of_subset (take_subset_pool B3 deadline mono depth row tail old new fit j)
  simpa only [List.length_take,Nat.min_eq_left length] using h

end Erdos41.FrontierRankCapacity
#print axioms Erdos41.FrontierRankCapacity.necessary
