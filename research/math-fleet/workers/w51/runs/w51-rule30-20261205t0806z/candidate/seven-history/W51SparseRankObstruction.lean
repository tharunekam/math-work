import W51SparseWhiteExtremal
import W51RankClock

/-! A phase-dependent masked east bit on every rank-preserving edge
excludes a singleton center clock. This uses the finite-rank
stabilization lemma and Rule30PrizeKit's masked Jen obstruction. -/
namespace W51.SparseRankObstruction
open W51.SevenHistory W51.SparseWhiteExtremal

theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (rank mode : Nat → Nat)
    (limit : Nat) (predict : Nat → Nat → Bool)
    (good : ∀ t, rank (t+1)<rank t ∨
      (rank (t+1)=rank t ∧ mode (t+1)=mode t ∧ mode t<limit ∧
        (s (T+t) 0 || s (T+t) 1)=predict (mode t) (t%P))) : False := by
  obtain ⟨A,k,_,stable⟩ := W51.RankClock.eventual
    (predict := fun k t => predict k (t%P)) good
  obtain ⟨v,late,off,miss⟩ := different_white s start update (T+A) P positive
    (fun t ht => clock t (by omega))
  let n := v-(T+A)
  have firstTime : T+(A+n)=v := by dsimp only [n]; omega
  have nextTime : T+(A+(n+P))=v+P := by omega
  have first := stable n
  have next := stable (n+P)
  have offNext : s (v+P) 0=false := (clock v (by omega)).trans off
  change (s (T+(A+n)) 0 || s (T+(A+n)) 1)=predict k ((A+n)%P) at first
  change (s (T+(A+(n+P))) 0 || s (T+(A+(n+P))) 1)=predict k ((A+(n+P))%P) at next
  rw [firstTime,off,Bool.false_or] at first
  rw [nextTime,offNext,Bool.false_or,←Nat.add_assoc,Nat.add_mod_right] at next
  exact miss (next.trans first.symm)

#print axioms excludes
end W51.SparseRankObstruction
