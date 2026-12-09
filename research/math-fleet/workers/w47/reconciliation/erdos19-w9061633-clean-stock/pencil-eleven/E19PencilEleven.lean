import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Exact chromatic number of the completed six-spoke Erdős 19 pencil.
Its thirteen points are twelve tips and the common hub 12. -/
namespace E19PencilEleven

def spokes : List Nat := [4099,4108,4144,4288,4864,7168]

def lines : List Nat :=
  spokes ++ (List.range 13).flatMap fun i =>
    ((List.range i).map fun j => 2^i + 2^j).filter fun e =>
      !(spokes.any fun s => (s &&& e) == e)

private def rename (v : Nat) : Nat :=
  if v=4 then 10 else if v=10 then 4 else v

/-- The cyclic one-factorization on eleven residues and an extra vertex. -/
def color (m : Nat) : Fin 11 :=
  let tips:=((List.range 12).filter m.testBit).map rename
  let sum:=(tips.filter (fun v=>v != 11)).sum
  ⟨(if tips.contains 11 then 2*sum else sum)%11,Nat.mod_lt _ (by decide)⟩

theorem spoke_colors : spokes.map (fun m => (color m).val)=[1,5,4,2,6,8] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : lines.all (fun x => lines.all fun y =>
    x == y || (x &&& y) == 0 || color x != color y)=true := by decide +kernel

theorem proper {x y : Nat} (hx : x∈lines) (hy : y∈lines)
    (different : x≠y) (meet : x &&& y≠0) : color x≠color y := by
  have ok:=List.all_eq_true.mp (List.all_eq_true.mp checked x hx) y hy
  simpa [different,meet] using ok

/-- Each argument chooses one of the eleven lines containing tip 0. -/
private def throughZero (i : Fin 11) : Nat :=
  if i.val=0 then 4099 else 1+2^(i.val+1)

private theorem belongs : ∀ i : Fin 11,throughZero i∈lines := by decide +kernel

private theorem clique : ∀ i j : Fin 11,i≠j →
    throughZero i≠throughZero j ∧ throughZero i &&& throughZero j≠0 := by decide +kernel

theorem lower_bound (k : Nat) (c : Nat → Fin k)
    (h : ∀ x∈lines,∀ y∈lines,x≠y → x &&& y≠0 → c x≠c y) : 11≤k := by
  have injects : Function.Injective (fun i : Fin 11 => c (throughZero i)) := by
    intro i j eq
    by_contra ne
    obtain ⟨different,meet⟩:=clique i j ne
    exact h _ (belongs i) _ (belongs j) different meet eq
  simpa using Fintype.card_le_of_injective _ injects

theorem exact_eleven :
    (∃ c : Nat → Fin 11,∀ x∈lines,∀ y∈lines,x≠y → x &&& y≠0 → c x≠c y) ∧
    (∀ k : Nat,(∃ c : Nat → Fin k,∀ x∈lines,∀ y∈lines,x≠y → x &&& y≠0 → c x≠c y) → 11≤k) :=
  ⟨⟨color,fun _ hx _ hy ne meet=>proper hx hy ne meet⟩,
    fun k ⟨c,h⟩=>lower_bound k c h⟩

end E19PencilEleven
#print axioms E19PencilEleven.exact_eleven
