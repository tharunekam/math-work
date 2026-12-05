module
public import FrontierExceptions

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier

theorem exact65535 (i : Fin 6) (lower : Nat) :
    (∀ n, lower ≤ n → n ≤ 65535 → HasWitnesses (i.val+1) n) ↔ Bound65535.lower i ≤ lower := by
  obtain ⟨j,hj⟩ := i
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hcases with h | h | h | h | h | h
  · subst j
    exact frontier_iff (cut:=5) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨0,by decide⟩ n hn hb) (fail4 (by decide))
  · subst j
    exact frontier_iff (cut:=7) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨1,by decide⟩ n hn hb) (fail6 (by decide))
  · subst j
    exact frontier_iff (cut:=12) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨2,by decide⟩ n hn hb) (fail11 (by decide))
  · subst j
    exact frontier_iff (cut:=61) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨3,by decide⟩ n hn hb) (fail60 (by decide))
  · subst j
    exact frontier_iff (cut:=421) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨4,by decide⟩ n hn hb) (fail420 (by decide))
  · subst j
    exact frontier_iff (cut:=52342) (by decide) (by decide)
      (fun n hn hb => short_witnesses ⟨5,by decide⟩ n hn hb) (fail52341 (by decide))

theorem exact1000000 (i : Fin 6) (lower : Nat) :
    (∀ n, lower ≤ n → n ≤ 1000000 → HasWitnesses (i.val+1) n) ↔ Bound1000000.lower i ≤ lower := by
  obtain ⟨j,hj⟩ := i
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hcases with h | h | h | h | h | h
  · subst j
    exact frontier_iff (cut:=5) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨0,by decide⟩ n hn hb) (fail4 (by decide))
  · subst j
    exact frontier_iff (cut:=7) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨1,by decide⟩ n hn hb) (fail6 (by decide))
  · subst j
    exact frontier_iff (cut:=12) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨2,by decide⟩ n hn hb) (fail11 (by decide))
  · subst j
    exact frontier_iff (cut:=136932) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨3,by decide⟩ n hn hb) (fail136931 (by decide))
  · subst j
    exact frontier_iff (cut:=136932) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨4,by decide⟩ n hn hb) (fail136931 (by decide))
  · subst j
    exact frontier_iff (cut:=850942) (by decide) (by decide)
      (fun n hn hb => million_witnesses ⟨5,by decide⟩ n hn hb) (fail850941 (by decide))

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.exact65535
#print axioms A154258.Bits.Multiplicity.Frontier.exact1000000
