import W51EvenWallCover
import W51EvenWall60Calibration

/-! A certificate at chunk c stores the surviving lanes after time 112.
Only chunk 1400 needs the additional check through time 114.  Keeping
the survivor mask also identifies all extremal initial conditions. -/
namespace W51.EvenWall60Bounds

open W51.EvenWallCheck W51.EvenWallSound W51.EvenWallCover W51.EvenWall60Calibration
open W51.ForcedHalf

def verified (c : Nat) : Bool :=
  decide (last113 c=target c) && (if c=1400 then check 60 115 18 c else true)

def Chunks (lo count : Nat) : Prop := ∀ c, lo≤c → c<lo+count → verified c=true

theorem block_of_fin (lo count : Nat) (h : ∀ i : Fin count, verified (lo+i.val)=true) :
    Chunks lo count := by
  intro c lower upper
  have eq : lo+(c-lo)=c := by omega
  simpa only [eq] using h ⟨c-lo,by omega⟩

theorem combine {lo a b : Nat} (first : Chunks lo a) (second : Chunks (lo+a) b) :
    Chunks lo (a+b) := by
  intro c low high
  by_cases left : c<lo+a
  · exact first c low left
  · exact second c (by omega) (by omega)

private theorem positive {X} (e : Evolves (fun _ => false) X) (K : Nat) (wk : 60≤K)
    (finite : ∀ j, 60≤j → X 0 j=false) (black : ∀ t, t<K → t%2=0 → X t 0=true) :
    (lastMask K 0 (initialRow 60 K 18 (chunk 60 18 X)) (W51.BitParallel.mask 18)).testBit
      (lane 18 X)=true := by
  apply survives e K 0 (lane 18 X) (W51.BitParallel.mask 18)
  · simp only [initialRow,List.length_append,reconstructed_length,List.length_replicate]
    omega
  · exact W51.BitParallel.mask_value _ _ (W51.SevenHistory.packed_bound _ _ _)
  · exact fun j _ => row_covers e 60 K 18 finite (fun t ht => black t (by omega)) j
  · intro t ht he
    simpa only [Nat.zero_add] using black t ht (by simpa only [Nat.zero_add] using he)

private theorem code_bound (X : Nat → Nat → Bool) : chunk 60 18 X<4096 :=
  chunk_bound 60 18 X

/-- A trajectory surviving through 112 must have one of exactly four
boundary-prefix codes, all in the same chunk. -/
theorem surviving_code (all : Chunks 0 4096) {X} (e : Evolves (fun _ => false) X)
    (finite : ∀ j, 60≤j → X 0 j=false)
    (black : ∀ t, t<113 → t%2=0 → X t 0=true) :
    chunk 60 18 X=1400 ∧ 1992≤lane 18 X ∧ lane 18 X<1996 := by
  let c := chunk 60 18 X
  let i := lane 18 X
  have yes : (last113 c).testBit i=true := positive e 113 (by decide) finite black
  have verifiedC := all c (Nat.zero_le _) (code_bound X)
  have eq : last113 c=target c := of_decide_eq_true (Bool.and_eq_true_iff.mp verifiedC).1
  rw [eq] at yes
  have hc : c=1400 := by
    by_cases here : c=1400
    · exact here
    · rw [target,if_neg here,Nat.zero_testBit] at yes
      contradiction
  have present : ((15 : Nat) <<< 1992).testBit i=true := by simpa only [target,if_pos hc] using yes
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at present
  have lo : 1992≤i := of_decide_eq_true present.1
  refine ⟨hc,lo,?_⟩
  apply Classical.byContradiction
  intro far
  have outside : (15 : Nat)<2^(i-1992) :=
    Nat.lt_of_lt_of_le (by decide : 15<2^4) (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have bad := present.2
  rw [Nat.testBit_lt_two_pow outside] at bad
  contradiction

/-- Upper bound in the sponsor's indexing: index zero here is physical
depth one, and K=115 includes the entire even observation at 114. -/
theorem deadline (all : Chunks 0 4096) {X} (e : Evolves (fun _ => false) X)
    (finite : ∀ j, 60≤j → X 0 j=false) : ∃ t, t≤114 ∧ t%2=0 ∧ X t 0=false := by
  apply Classical.byContradiction
  intro no
  have black (t : Nat) (ht : t<115) (he : t%2=0) : X t 0=true := by
    cases observation : X t 0 with
    | false => exact False.elim (no ⟨t,by omega,he,observation⟩)
    | true => rfl
  have id := (surviving_code all e finite (fun t ht => black t (by omega))).1
  have h := (Bool.and_eq_true_iff.mp (all (chunk 60 18 X) (Nat.zero_le _) (code_bound X))).2
  rw [if_pos id] at h
  have empty : lastMask 115 0 (initialRow 60 115 18 (chunk 60 18 X)) (W51.BitParallel.mask 18)=0 :=
    of_decide_eq_true h
  have impossible := positive e 115 (by decide) finite black
  rw [empty,Nat.zero_testBit] at impossible
  contradiction

#print axioms block_of_fin
#print axioms combine
#print axioms surviving_code
#print axioms deadline
end W51.EvenWall60Bounds
