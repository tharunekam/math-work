import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! A short distinguishing prefix for two cyclic words characterizes all
translations between their infinite repetitions, with independent offsets. -/
namespace W51.SponsorLockTranslation

theorem offsets_iff (w m : Nat) (positive : 0<w) (word : Nat → Nat)
    (separate : ∀ p q : Fin 2, ∀ r : Fin w, p.val≠q.val ∨ 0<r.val →
      ∃ i : Fin m, (word p.val).testBit ((i.val+r.val)%w)≠(word q.val).testBit (i.val%w))
    (p q : Fin 2) (x y : Nat) :
    (∀ k, (word p.val).testBit ((k+x)%w)=(word q.val).testBit ((k+y)%w)) ↔
      p.val=q.val ∧ x%w=y%w := by
  constructor
  · intro equal
    have xb := Nat.mod_lt x positive
    have yb := Nat.mod_lt y positive
    let h := x%w+w-y%w
    let r := h%w
    have when_zero (z : r=0) : x%w=y%w := by
      by_cases lt : x%w<y%w
      · have hs : h<w := by dsimp [h]; omega
        have hr : r=h := Nat.mod_eq_of_lt hs
        dsimp [h] at hr
        omega
      · have hs : h=x%w-y%w+w := by dsimp [h]; omega
        have hr : r=x%w-y%w := by
          change h%w=_
          rw [hs,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        omega
    apply Classical.byContradiction
    intro bad
    have different : p.val≠q.val ∨ 0<r := by
      by_cases pp : p.val=q.val
      · right
        by_cases z : r=0
        · exact False.elim (bad ⟨pp,when_zero z⟩)
        · omega
      · exact Or.inl pp
    obtain ⟨i,apart⟩ := separate p q ⟨r,Nat.mod_lt _ positive⟩ different
    let k := i.val+w-y%w
    have right : (k+y)%w=i.val%w := by
      rw [←Nat.add_mod_mod k y w,show k+y%w=i.val+w by dsimp [k]; omega,Nat.add_mod_right]
    have left : (k+x)%w=(i.val+r)%w := by
      change (k+x)%w=(i.val+h%w)%w
      rw [Nat.add_mod_mod,←Nat.add_mod_mod k x w,show k+x%w=i.val+h by dsimp [k,h]; omega]
    exact apart (by simpa only [left,right] using equal k)
  · rintro ⟨phase,off⟩ k
    rw [phase,←Nat.add_mod_mod k x w,off,Nat.add_mod_mod]

#print axioms offsets_iff
end W51.SponsorLockTranslation
