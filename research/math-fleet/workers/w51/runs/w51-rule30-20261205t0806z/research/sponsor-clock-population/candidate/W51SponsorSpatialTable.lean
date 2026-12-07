import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! A finite circular table can certify every depth and time of the
zero-boundary sideways reconstruction. Depth zero is an explicit wall;
positive depths are represented with their separate residue convention. -/
namespace W51.SponsorSpatialTable

open Ruliology.CellularAutomata.Rule30ZeroBoundary (recon recon_two)

def sheet (width period : Nat) (rows : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, t => (rows (t%period)).testBit (k%width)

structure Valid (w n : Nat) (rows : Nat → Nat) (a : Nat → Bool) : Prop where
  first : ∀ t : Fin n, sheet w n rows 1 t.val=a t.val
  edge : ∀ t : Fin n, sheet w n rows 2 t.val=
    xor (sheet w n rows 1 (t.val+1)) (sheet w n rows 1 t.val || sheet w n rows 0 t.val)
  middle : ∀ i : Fin w, ∀ t : Fin n, sheet w n rows (i.val+3) t.val=
    xor (sheet w n rows (i.val+2) (t.val+1)) (sheet w n rows (i.val+2) t.val || sheet w n rows (i.val+1) t.val)

theorem local_rule {w n : Nat} {rows : Nat → Nat} {a : Nat → Bool}
    (width : 0<w) (period : 0<n) (valid : Valid w n rows a) (k t : Nat) :
    sheet w n rows (k+2) t=xor (sheet w n rows (k+1) (t+1))
      (sheet w n rows (k+1) t || sheet w n rows k t) := by
  cases k with
  | zero =>
    have edge := valid.edge ⟨t%n,Nat.mod_lt _ period⟩
    simpa only [sheet,Nat.mod_mod,Nat.mod_add_mod] using edge
  | succ i =>
    have middle := valid.middle ⟨i%w,Nat.mod_lt _ width⟩ ⟨t%n,Nat.mod_lt _ period⟩
    simpa only [sheet,Nat.mod_mod,Nat.mod_add_mod] using middle

theorem sound {w n : Nat} {rows : Nat → Nat} {a : Nat → Bool}
    (width : 0<w) (period : 0<n) (clock : ∀ t, a t=a (t%n))
    (valid : Valid w n rows a) : ∀ k t, recon a k t=sheet w n rows k t
  | 0, _ => rfl
  | 1, t => by
    have first := valid.first ⟨t%n,Nat.mod_lt _ period⟩
    change a t=(rows (t%n)).testBit (0%w)
    rw [clock t]
    simpa only [sheet,Nat.mod_mod] using first.symm
  | k+2, t => by
    rw [recon_two,sound width period clock valid (k+1) (t+1),
      sound width period clock valid (k+1) t,sound width period clock valid k t]
    exact (local_rule width period valid k t).symm

#print axioms local_rule
#print axioms sound
end W51.SponsorSpatialTable
