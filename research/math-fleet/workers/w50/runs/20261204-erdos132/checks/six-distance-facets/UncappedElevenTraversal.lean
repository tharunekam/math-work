import UncappedElevenClique

namespace Erdos132.UncappedEleven
open Erdos132.SixPinClique

def safe (b : Bank) (p : State) : Nat → Prop
  | 0 => 2≤(rareHues b p).length
  | n+1 => ∀ next∈successors b p, safe b next n

theorem all_nil {α : Type} {P : α → Prop} : ∀ x∈([] : List α), P x := by
  intro x hx
  exact False.elim (List.not_mem_nil hx)

theorem all_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (first : P x) (rest : ∀ y∈xs, P y) : ∀ y∈x::xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|later
  · exact first
  · exact rest y later

theorem safe_levels (b : Bank) (m k : Nat) (ok : ∀ p∈states b k,safe b p m) :
    ∀ p∈states b (k+m),safe b p 0 := by
  induction m generalizing k with
  | zero => simpa using ok
  | succ m ih =>
    have next : ∀ p∈states b (k+1),safe b p m := by
      intro p hp
      obtain ⟨old,was,child⟩:=List.mem_flatMap.mp hp
      exact ok old was p child
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) next

theorem checked_of_safe (b : Bank) (root : safe b ⟨[],[]⟩ 5) : checked b=true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  exact safe_levels b 5 0 (all_cons root all_nil) p hp
end Erdos132.UncappedEleven
