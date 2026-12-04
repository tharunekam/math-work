import TransferRows0
import TransferRows1
import TransferRows2
import TransferRows3

namespace OeisA271648.Transfer

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem combineIndex : ∀ i : State,
    (4 * (24 * (i.val/96) + (i.val/4)%24) + i.val%4) % 370 = i.val := by
  decide +kernel

private theorem checked (i : State) : RowOK i := by
  have groups (g : Fin 4) (a : Fin 24) (o : Fin 4) :
      RowOK (blockState (24*g.val+a.val) o) := by
    fin_cases g
    · exact checkedGroup0 a o
    · exact checkedGroup1 a o
    · exact checkedGroup2 a o
    · exact checkedGroup3 a o
  let g : Fin 4 := ⟨i.val/96, by omega⟩
  let a : Fin 24 := ⟨(i.val/4)%24, by omega⟩
  let o : Fin 4 := ⟨i.val%4, by omega⟩
  have he : blockState (24*g.val+a.val) o = i := by
    apply Fin.ext
    exact combineIndex i
  exact he ▸ groups g a o

private theorem layer_zero (i : State) : accepting i = layer 0 i := (checked i).1

private theorem layer_step (k : Fin 7) (i : State) :
    pull (layer k.val) i = layer (k.val+1) i := by
  rw [← fastPull_eq]
  exact (checked i).2.1 k

private theorem basis_zero (i : State) : layer 7 i = basis 0 i := (checked i).2.2.1

private theorem first_half (j : Fin 8) (i : State) :
    pull (basis j) i = half j i := by
  rw [← fastPull_eq]
  exact (checked i).2.2.2.1 j

private theorem second_half (j : Fin 8) (i : State) :
    pull (half j) i = basis j i + basis (nextJet j) i := by
  rw [← fastPull_eq]
  exact (checked i).2.2.2.2 j

theorem initial_walk : walk 7 accepting = basis 0 := by
  have h : ∀ k : Nat, k ≤ 7 → walk k accepting = layer k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact funext layer_zero
    | succ k ih =>
      intro hk
      rw [show k+1 = 1+k by omega, walk_append, ih (by omega)]
      funext i
      change pull (layer k) i = layer (1+k) i
      simpa only [Nat.add_comm 1 k] using layer_step ⟨k, by omega⟩ i
  exact (h 7 (by decide)).trans (funext basis_zero)

theorem shift_basis (j : Fin 8) : pull (pull (basis j)) = basis j + basis (nextJet j) := by
  rw [show pull (basis j) = half j from funext (first_half j)]
  exact funext (second_half j)

def jetPoly (j : Fin 8) (x : ℤ) : ℤ :=
  match j.val with
  | 0 => 32*x^6 + 96*x^5 + 80*x^4 + 16*x^3 + 38*x^2 + 59*x + 39
  | 1 => 192*x^5 + 960*x^4 + 1920*x^3 + 1968*x^2 + 1116*x + 321
  | 2 => 960*x^4 + 5760*x^3 + 13440*x^2 + 14496*x + 6156
  | 3 => 3840*x^3 + 23040*x^2 + 48000*x + 34656
  | 4 => 11520*x^2 + 57600*x + 74880
  | 5 => 23040*x + 69120
  | 6 => 23040
  | _ => 0

private theorem poly_step (j : Fin 8) (x : ℤ) :
    jetPoly j (x+1) = jetPoly j x + jetPoly (nextJet j) x := by
  fin_cases j <;> norm_num [jetPoly, nextJet] <;> ring

private theorem initial_coordinate : ∀ j : Fin 8, 3 * basis j 0 = jetPoly j 2 := by
  decide +kernel

theorem propagated (t : Nat) (j : Fin 8) :
    3 * walk (2*t) (basis j) 0 = jetPoly j ((t:ℤ)+2) := by
  induction t generalizing j with
  | zero => exact initial_coordinate j
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, walk_append]
    change 3 * walk (2*t) (pull (pull (basis j))) 0 = _
    rw [shift_basis, walk_add_vec]
    change 3 * (walk (2*t) (basis j) 0 + walk (2*t) (basis (nextJet j)) 0) = _
    rw [mul_add, ih j, ih (nextJet j), ← poly_step]
    congr 1

/-- Exact formula for accepted word counts of the explicit transfer matrix.
The source conjecture additionally requires the permutation-word bijection. -/
theorem graph_formula (n : Nat) (hn : 2 ≤ n) :
    3 * walk (2*n+3) accepting 0 =
      32*(n:ℤ)^6 + 96*(n:ℤ)^5 + 80*(n:ℤ)^4 + 16*(n:ℤ)^3 +
      38*(n:ℤ)^2 + 59*(n:ℤ) + 39 := by
  let t := n-2
  have hlen : 2*n+3 = 2*t+7 := by dsimp [t]; omega
  rw [hlen, walk_append, initial_walk, propagated]
  have hnum : (t:ℤ)+2 = n := by dsimp [t]; omega
  rw [hnum]
  rfl

end OeisA271648.Transfer
