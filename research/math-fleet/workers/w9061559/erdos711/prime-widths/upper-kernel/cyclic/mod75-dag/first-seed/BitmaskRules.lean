prelude
import RowDAGSoundness
import Init.Data.Nat.Bitwise.Basic

namespace CyclicHall.RowDAG.Cert

def allow : Nat → Nat → Bool
  | 0, x => x == 0
  | r+1, x => x == 0 || allow r (x &&& (x-1))

abbrev Judg (r : Nat) := Rejection (fun x y : Nat => x ||| y) (fun x => allow r x = true)

theorem consAll {P : Nat → Prop} {x : Nat} {xs : List Nat}
    (hx : P x) (ht : ∀ y ∈ xs, P y) : ∀ y ∈ x::xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with heq | hmem
  · exact heq.symm ▸ hx
  · exact ht y hmem

theorem nilAll {P : Nat → Prop} : ∀ y ∈ ([] : List Nat), P y := by
  intro y hy
  cases hy

def phase (p a : Nat) : Nat := (List.range (111 / p)).foldl
  (fun mask j => mask ||| ((1 : Nat) <<< ((a+j*p)%75))) 0

def options (r base p : Nat) : List Nat :=
  (((List.range 75).map (fun a =>
    let m := phase p a
    m - (m &&& base))).filter (allow r)).eraseDups

end CyclicHall.RowDAG.Cert
