import ControlledClockGeneration
import PhysicalClockPrograms

namespace Rule30PhysicalMask

open Rule30Control (legalGroup)
open Rule30PhysicalStrip (attainable attainable_comp)

private def positiveBlocks (w M : Nat) : Submonoid (legalGroup w × PhaseBit) where
  carrier := {g | ∃ n, attainable w (n*M) (fun x => g.1.val x) ∧ g.2=onPhase^n}
  one_mem' := by
    refine ⟨0,?_,?_⟩
    · rw [Nat.zero_mul]
      exact ⟨fun _ => false,fun _ => false,fun _ => rfl⟩
    · exact (pow_zero _).symm
  mul_mem' := by
    rintro g h ⟨n,hg,eg⟩ ⟨m,hh,eh⟩
    refine ⟨m+n,?_,?_⟩
    · rw [Nat.add_mul]
      exact attainable_comp (f:=(fun x => h.1.val x)) (g:=(fun x => g.1.val x)) hh hg
    · change g.2 * h.2 = _
      rw [eg,eh,Nat.add_comm,pow_add]

private def positiveGroup (w M : Nat) : Subgroup (legalGroup w × PhaseBit) where
  __ := positiveBlocks w M
  inv_mem' := by
    intro a ha
    show a⁻¹ ∈ positiveBlocks w M
    rw [← one_mul a⁻¹, ← pow_one a, ← pow_orderOf_eq_one a, ← pow_sub a (orderOf_pos a)]
    exact (positiveBlocks w M).pow_mem ha (orderOf a - 1)

private theorem all_positive_signed (r m w : Nat) (clock : w≤2*2^r)
    (lengthBound : w≤2*(2^r*m)) (g : legalGroup w × PhaseBit) :
    ∃ n, attainable w (n*(2^r*m)) (fun x => g.1.val x) ∧ g.2=onPhase^n := by
  have gen : Subgroup.closure (signedBlocks w (2^r*m)) ≤ positiveGroup w (2^r*m) := by
    apply Subgroup.closure_le.mpr
    intro a ha
    obtain ⟨⟨p,q,h⟩,hs⟩ := ha
    change ∃ n, attainable w (n*(2^r*m)) (fun x => a.1.val x) ∧ a.2=onPhase^n
    refine ⟨1,?_,?_⟩
    · rw [Nat.one_mul]
      exact ⟨p,q,fun x => (h x).symm⟩
    · rw [pow_one,hs]
  rw [controlled_strip_clock_generation r m w clock lengthBound] at gen
  exact gen (show g∈(⊤ : Subgroup (legalGroup w × PhaseBit)) from trivial)

/-- One common pair of binary western sequences realizes the specified map on
all initial strip states, at each sufficiently large normalized block count. -/
theorem eventually_every_legal_map (r m w : Nat) (clock : w≤2*2^r)
    (lengthBound : w≤2*(2^r*m)) (g : legalGroup w) :
    ∃ N, ∀ t, N≤t → attainable w (t*(2^r*m)) (fun x => g.val x) := by
  obtain ⟨L,hl,par⟩ := all_positive_signed r m w clock lengthBound (1,onPhase)
  have odd : L%2=1 := by
    by_contra hn
    have even : L=2*(L/2) := by omega
    change onPhase=onPhase^L at par
    rw [even,pow_mul,show onPhase^2=1 by decide,one_pow] at par
    exact (show onPhase≠1 by decide) par
  obtain ⟨n,hg,_⟩ := all_positive_signed r m w clock lengthBound (g,1)
  exact ⟨n+(2^w-1)*(L-1),Rule30PhysicalStrip.all_late_block_lengths odd hl
    (Rule30PhysicalStrip.dyadic_physical_idle w (2^r*m)) hg⟩

/-- A single finite threshold works for every legal triangular map at this
width. The realizing programs can depend on the map and the elapsed time. -/
theorem eventually_every_legal_map_uniform (r m w : Nat) (clock : w≤2*2^r)
    (lengthBound : w≤2*(2^r*m)) :
    ∃ N, ∀ t, N≤t → ∀ g : legalGroup w,
      attainable w (t*(2^r*m)) (fun x => g.val x) := by
  classical
  letI := Fintype.ofFinite (legalGroup w)
  choose threshold covers using eventually_every_legal_map r m w clock lengthBound
  refine ⟨Finset.univ.sup threshold,?_⟩
  intro t ht g
  exact covers g t (le_trans (Finset.le_sup (f:=threshold) (Finset.mem_univ g)) ht)

#print axioms eventually_every_legal_map
#print axioms eventually_every_legal_map_uniform

end Rule30PhysicalMask
