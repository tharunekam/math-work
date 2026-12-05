module

prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Classical
public import Init.Omega
import Init.ByCases
import Init.RCases

@[expose] public section
namespace A154258.FiftyCore

structure Witness where
  shift : Nat
  s : Nat
  t : Nat
deriving DecidableEq

def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := fibPair n; (p.2,p.1+p.2)

def good (e : Witness) (par : Nat) : Bool :=
  decide (1 < e.s ∧ 1 < e.t ∧
    (((fibPair e.s).1 % 2 = 1) ∨ ((fibPair e.t).1 % 2 = 1)) ∧
    e.shift = (fibPair e.s).1 + (fibPair e.t).1 ^ 2 ∧ (1+e.shift)%2=par)

def lowCheck (w : List Witness) (rs : List Nat) (p : Nat) : Bool :=
  decide (rs[p]! < p) && w.all (fun e => decide (e.shift % p ≠ rs[p]!))

theorem all_moduli {w : List Witness} {rs : List Nat}
    (len : w.length = 50)
    (small : ∀ p : Fin 51, 2 ≤ p.val → lowCheck w rs p.val = true) :
    ∀ p : Nat, 2 ≤ p → ∃ a < p, ∀ e ∈ w, e.shift%p ≠ a := by
  intro p hp
  by_cases h : p < 51
  · have tab := small ⟨p,h⟩ hp
    simp only [lowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at tab
    exact ⟨rs[p]!,tab.1,tab.2⟩
  · let vals := w.map (fun e => e.shift % p)
    have miss : ¬ List.range 51 ⊆ vals := by
      intro sub
      have le := List.nodup_range.length_le_of_subset sub
      simp only [List.length_range,vals,List.length_map,len] at le
      omega
    have ex : ∃ a ∈ List.range 51, a ∉ vals := by
      apply Classical.byContradiction
      intro neg
      apply miss
      intro a ha
      exact Classical.byContradiction (fun hmem => neg ⟨a,ha,hmem⟩)
    obtain ⟨a,ha,absent⟩ := ex
    refine ⟨a,by have hlt := List.mem_range.mp ha; omega,?_⟩
    intro e he same
    exact absent (List.mem_map.mpr ⟨e,he,same⟩)

end A154258.FiftyCore
#print axioms A154258.FiftyCore.all_moduli
