import W51ForcedSparseSeed

/-! For a fixed count of initial black cells and a fixed driver, a
pointwise eventual-witness assertion implies that the finite branching
checker accepts at some common finite horizon. -/
namespace W51.ForcedSparseCompact

open W51.ForcedSparseSeed W51.ForcedWordTree W51.ForcedPacked W51.ForcedWordReduction

private theorem seek_agrees (p z fuel t n : Nat) :
    (seek p z fuel t n).isSome=tail p z fuel t n := by
  induction fuel generalizing t n with
  | zero => rfl
  | succ fuel ih =>
    cases h : gate (digit p z t) n (digit p z (t+1)) with
    | false =>
      rw [seek,tail,h]
      exact ih (t+1) (tick (digit p z t) n)
    | true => rw [seek,tail,h]

private theorem persistent (p z fuel t n age cap : Nat) (found : seek p z fuel t n=some age)
    (enough : fuel≤cap) : seek p z cap t n=some age := by
  induction fuel generalizing t n cap with
  | zero => cases found
  | succ fuel ih =>
    cases cap with
    | zero => omega
    | succ cap =>
      by_cases now : gate (digit p z t) n (digit p z (t+1))=true
      · simpa only [seek,if_pos now] using found
      · simp only [seek,if_neg now] at found ⊢
        exact ih _ _ _ found (by omega)

/-- A common bound for finitely many eventual bound assertions. -/
theorem bounded_family (n : Nat) (P : Nat → Nat → Prop)
    (each : ∀ i, i<n → ∃ b, ∀ c, b≤c → P i c) :
    ∃ b, ∀ c, b≤c → ∀ i, i<n → P i c := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨a,first⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨b,last⟩ := each n (by omega)
    refine ⟨max a b,?_⟩
    intro c big i inside
    by_cases early : i<n
    · exact first c (by omega) i early
    · rw [show i=n by omega]
      exact last c (by omega)

def Pointwise (p z r n low : Nat) : Prop :=
  ∀ xs : List Nat, Ordered low xs → xs.length≤r → ∃ t, WitnessAt p z (place n xs) t

/-- Finite positions may escape to infinity in the quantifier. The
root witness removes all sufficiently distant first positions at once,
leaving only the finitely many recursive checks below its age. -/
theorem complete (p z r n low : Nat) (all : Pointwise p z r n low) :
    ∃ budget, ∀ cap, budget≤cap → check p z cap r n low=true := by
  induction r generalizing n low with
  | zero =>
    obtain ⟨a,hit⟩ := all [] True.intro (Nat.le_refl _)
    have tailHit := (tail_iff p z n (a+1) 0).mpr ⟨a,Nat.zero_le _,by omega,hit⟩
    have found : (seek p z (a+1) 0 n).isSome=true := (seek_agrees _ _ _ _ _).trans tailHit
    cases e : seek p z (a+1) 0 n with
    | none => rw [e] at found; contradiction
    | some t =>
      refine ⟨a+1,?_⟩
      intro cap enough
      rw [check,persistent _ _ _ _ _ _ _ e enough]
  | succ r ih =>
    obtain ⟨a,hit⟩ := all [] True.intro (Nat.zero_le _)
    have tailHit := (tail_iff p z n (a+1) 0).mpr ⟨a,Nat.zero_le _,by omega,hit⟩
    have found : (seek p z (a+1) 0 n).isSome=true := (seek_agrees _ _ _ _ _).trans tailHit
    cases e : seek p z (a+1) 0 n with
    | none => rw [e] at found; contradiction
    | some t =>
      let P := fun i cap => check p z cap r (2^(low+i)+n) (low+i+1)=true
      have child (i : Nat) (_ : i<t+1-low) : ∃ b, ∀ c, b≤c → P i c := by
        apply ih
        intro xs order howMany
        apply all ((low+i)::xs) ⟨by omega,order⟩
        simpa only [List.length_cons,Nat.succ_le_succ_iff] using howMany
      obtain ⟨b,checks⟩ := bounded_family (t+1-low) P child
      refine ⟨max (a+1) b,?_⟩
      intro cap enough
      rw [check,persistent _ _ _ _ _ _ _ e (by omega)]
      apply List.all_eq_true.mpr
      intro i inside
      exact checks cap (by omega) i (List.mem_range.mp inside)

/-- The pointwise infinite-position statement and a single accepting
finite computation are equivalent for every fixed sparse budget. -/
theorem pointwise_iff (p z r n low : Nat) (small : n<2^low) :
    Pointwise p z r n low ↔ ∃ cap, check p z cap r n low=true := by
  constructor
  · intro all
    obtain ⟨budget,valid⟩ := complete p z r n low all
    exact ⟨budget,valid budget (Nat.le_refl _)⟩
  · rintro ⟨cap,pass⟩ xs order few
    obtain ⟨t,_,hit⟩ := sound p z cap r n low xs order small few pass
    exact ⟨t,hit⟩

#print axioms bounded_family
#print axioms complete
#print axioms pointwise_iff
end W51.ForcedSparseCompact
