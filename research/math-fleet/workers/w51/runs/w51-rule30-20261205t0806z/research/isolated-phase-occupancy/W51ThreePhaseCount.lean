import W51JointDrivers
import W51PeriodThreeGate

namespace W51.ThreePhaseCount
open W51.AllIsolatedPhases (Clears Hits Isolated)
open W51.JointDrivers (Full FullRows Extra)
open W51.MixedObservations (Row Avoids)
open W51.ForcedPrefixes (pad)
open W51.PeriodThreeGate (digit Adj Single covers separation unique_pair row_count)

private noncomputable def survive (h z : Nat) : Finset (Row h) := by
  classical
  exact Finset.univ.filter (Avoids (digit z))

private theorem mem_survive {h z : Nat} (a : Row h) :
    a∈survive h z ↔ Avoids (digit z) a := by classical simp [survive]

private theorem avoids_iff (h : Nat) (a : Row h) (w : Nat → Bool) :
    Avoids w a ↔ ¬Hits w (pad a) h := by
  constructor
  · intro legal violation
    obtain ⟨t,ht,on,e⟩ := violation
    exact legal ⟨t,ht⟩ on e
  · intro no i on bad
    exact no ⟨i.val,i.isLt,on,bad⟩

private theorem primitive (z : Nat) (hz : 0<z) (small : z<8) :
    (∀ t,digit z (t+3)=digit z t) ∧ (∃ t,digit z t=true) ∧ (Isolated (digit z) ↔ Single z) := by
  have flags : ∀ u : Fin 8, 0<u.val → (∃ i : Fin 3,digit u.val i.val=true) ∧
      ((∀ i : Fin 3,digit u.val i.val=true → digit u.val (i.val+1)=false) ↔ Single u.val) := by
    decide +kernel
  obtain ⟨someBlack,finite⟩ := flags ⟨z,small⟩ hz
  obtain ⟨i,on⟩ := someBlack
  refine ⟨fun t => by simp only [digit,Nat.add_mod_right],⟨i.val,on⟩,?_⟩
  constructor
  · exact fun iso => finite.mp (fun r => iso r.val)
  · intro single t color
    have x : digit z (t%3)=digit z t := by simp only [digit,Nat.mod_mod]
    have y : digit z (t%3+1)=digit z (t+1) := by
      unfold digit
      rw [show (t%3+1)%3=(t+1)%3 by omega]
    exact y.symm.trans (finite.mpr single ⟨t%3,by omega⟩ (x.trans color))

private theorem fails_full (h : Nat) (a : Row h) :
    ¬Full 3 h (pad a) ↔ ∃ z, 0<z ∧ z<8 ∧ a∈survive h z := by
  constructor
  · intro bad
    by_contra absent
    apply bad
    intro w clock black
    obtain ⟨z,hz,small,eq⟩ := covers w clock black
    by_contra no
    apply absent
    refine ⟨z,hz,small,(mem_survive a).mpr ((avoids_iff h a _).mpr ?_)⟩
    rwa [eq]
  · rintro ⟨z,hz,small,safe⟩ hit
    obtain ⟨clock,black,_⟩ := primitive z hz small
    exact (avoids_iff h a _).mp ((mem_survive a).mp safe) (hit _ clock black)

private theorem fails_isolated (h : Nat) (a : Row h) :
    ¬Clears 3 h (pad a) ↔ ∃ z, Single z ∧ a∈survive h z := by
  constructor
  · intro bad
    by_contra absent
    apply bad
    intro w clock black iso
    obtain ⟨z,hz,small,eq⟩ := covers w clock black
    have single : Single z := (primitive z hz small).2.2.mp (by rwa [eq])
    by_contra no
    apply absent
    refine ⟨z,single,(mem_survive a).mpr ((avoids_iff h a _).mpr ?_)⟩
    rwa [eq]
  · rintro ⟨z,single,safe⟩ hit
    have positive : 0<z := by unfold Single at single; omega
    have small : z<8 := by unfold Single at single; omega
    obtain ⟨clock,black,iso⟩ := primitive z positive small
    exact (avoids_iff h a _).mp ((mem_survive a).mp safe) (hit _ clock black (iso.mpr single))

private noncomputable def part (h z : Nat) : Finset (Row h) := by
  classical
  exact if z=7 then survive h z else survive h z \ survive h (7-z)

private theorem component (h : Nat) (six : 6≤h) (a : Row h) (z : Nat) (adj : Adj z) :
    a∈part h z ↔ a∈survive h z ∧ Clears 3 h (pad a) := by
  classical
  constructor
  · intro inside
    have safe : a∈survive h z := by
      by_cases top : z=7
      · simpa only [part,if_pos top] using inside
      · have e : a∈survive h z \ survive h (7-z) := by simpa only [part,if_neg top] using inside
        exact (Finset.mem_sdiff.mp e).1
    refine ⟨safe,?_⟩
    by_contra bad
    obtain ⟨y,single,other⟩ := (fails_isolated h a).mp bad
    have pos : 0<y := by unfold Single at single; omega
    have small : y<8 := by unfold Single at single; omega
    have alternatives := separation h z y six adj pos small a ((mem_survive a).mp safe) ((mem_survive a).mp other)
    have complement : z+y=7 := by unfold Adj at adj; unfold Single at single; omega
    have top : z≠7 := by omega
    have e : a∈survive h z \ survive h (7-z) := by simpa only [part,if_neg top] using inside
    exact (Finset.mem_sdiff.mp e).2 (by simpa only [show 7-z=y by omega] using other)
  · rintro ⟨safe,ok⟩
    by_cases top : z=7
    · simpa only [part,if_pos top] using safe
    · rw [part,if_neg top,Finset.mem_sdiff]
      refine ⟨safe,?_⟩
      intro other
      have single : Single (7-z) := by unfold Adj at adj; unfold Single; omega
      exact (fails_isolated h a).mpr ⟨7-z,single,other⟩ ok

private theorem component_count (m z : Nat) (adj : Adj z) :
    (part (m*3) z).card=(if z=7 then 1 else 2^m-1) := by
  classical
  let h := m*3
  have number : (survive h z).card=(if z=7 then 1 else 2^m) := by
    have eq := row_count m z adj
    rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype (survive h z) (fun a => mem_survive a)] at eq
    exact eq
  by_cases top : z=7
  · simpa only [h,part,if_pos top] using number
  · have bound : z<8 := by unfold Adj at adj; omega
    have uniq := unique_pair h (7-z) z (by omega) bound (by omega)
    have one : ((survive h (7-z)) ∩ (survive h z)).card=1 := by
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simpa only [Finset.mem_inter,mem_survive] using uniq
    change (part h z).card=_
    simp only [part,if_neg top,Finset.card_sdiff,one,number]

private noncomputable def joined (h : Nat) : Finset (Row h) := by
  classical
  exact part h 3 ∪ part h 5 ∪ part h 6 ∪ part h 7

private theorem joined_spec (h : Nat) (six : 6≤h) (a : Row h) :
    a∈joined h ↔ Clears 3 h (pad a) ∧ ¬Full 3 h (pad a) := by
  classical
  simp only [joined,Finset.mem_union]
  constructor
  · intro here
    have fromPart (z : Nat) (adj : Adj z) (e : a∈part h z) :
        Clears 3 h (pad a) ∧ ¬Full 3 h (pad a) := by
      obtain ⟨safe,clear⟩ := (component h six a z adj).mp e
      exact ⟨clear,(fails_full h a).mpr ⟨z,by unfold Adj at adj; omega,by unfold Adj at adj; omega,safe⟩⟩
    rcases here with ((e|e)|e)|e
    · exact fromPart 3 (by decide) e
    · exact fromPart 5 (by decide) e
    · exact fromPart 6 (by decide) e
    · exact fromPart 7 (by decide) e
  · rintro ⟨clear,bad⟩
    obtain ⟨z,pos,bound,safe⟩ := (fails_full h a).mp bad
    have notSingle : ¬Single z := fun single => (fails_isolated h a).mpr ⟨z,single,safe⟩ clear
    have adj : Adj z := by unfold Adj; unfold Single at notSingle; omega
    have inPart := (component h six a z adj).mpr ⟨safe,clear⟩
    rcases adj with hz | hz | hz | hz <;> subst z <;> tauto

private noncomputable def extraEquiv (m : Nat) : Extra m 3 ≃
    {a : Row (m*3) // Clears 3 (m*3) (pad a) ∧ ¬Full 3 (m*3) (pad a)} where
  toFun a := ⟨a.val.val,a.val.property,a.property⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The three two-black words each contribute 2^m−1 additional rows.
Their complementary pulses account for the one row removed from each.
The all-black word contributes one further row. -/
theorem extra_three (m : Nat) (enough : 2≤m) :
    Nat.card (Extra m 3)=3*(2^m-1)+1 := by
  classical
  let h := m*3
  have six : 6≤h := by dsimp [h]; omega
  have disjoint (z y : Nat) (az : Adj z) (ay : Adj y) (ne : z≠y) :
      Disjoint (part h z) (part h y) := by
    apply Finset.disjoint_left.mpr
    intro a first second
    have hz := (component h six a z az).mp first
    have hy := (component h six a y ay).mp second
    have pos : 0<y := by unfold Adj at ay; omega
    have small : y<8 := by unfold Adj at ay; omega
    have alt := separation h z y six az pos small a ((mem_survive a).mp hz.1) ((mem_survive a).mp hy.1)
    unfold Adj at az ay
    omega
  have d35 := disjoint 3 5 (by decide) (by decide) (by decide)
  have d36 := disjoint 3 6 (by decide) (by decide) (by decide)
  have d37 := disjoint 3 7 (by decide) (by decide) (by decide)
  have d56 := disjoint 5 6 (by decide) (by decide) (by decide)
  have d57 := disjoint 5 7 (by decide) (by decide) (by decide)
  have d67 := disjoint 6 7 (by decide) (by decide) (by decide)
  have merge {a b c : Finset (Row h)} (ac : Disjoint a c) (bc : Disjoint b c) :
      Disjoint (a ∪ b) c := by
    apply Finset.disjoint_left.mpr
    intro i inside right
    rcases Finset.mem_union.mp inside with left | middle
    · exact Finset.disjoint_left.mp ac left right
    · exact Finset.disjoint_left.mp bc middle right
  have c3 : (part h 3).card=2^m-1 := component_count m 3 (by decide)
  have c5 : (part h 5).card=2^m-1 := component_count m 5 (by decide)
  have c6 : (part h 6).card=2^m-1 := component_count m 6 (by decide)
  have c7 : (part h 7).card=1 := component_count m 7 (by decide)
  rw [Nat.card_congr (extraEquiv m),Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (joined h) (joined_spec h six),joined,
    Finset.card_union_of_disjoint (merge (merge d37 d57) d67),
    Finset.card_union_of_disjoint (merge d36 d56),Finset.card_union_of_disjoint d35,c3,c5,c6,c7]
  omega

theorem exact_three (m : Nat) (enough : 2≤m) :
    Nat.card (FullRows m 3)=(2^m-1)^3-(3*2^m-2) := by
  have sum := W51.JointDrivers.partition m 3 (by decide)
  have excess := extra_three m enough
  have positive := Nat.two_pow_pos m
  omega

private theorem no_first_round (a : Row 3) : ¬Full 3 3 (pad a) := by
  have short : ∀ x : Fin 8, ∃ z : Fin 8, 0<z.val ∧
      ∀ i : Fin 3,digit z.val i.val=true →
        W51.ForcedHalf.simulate (digit z.val) x.val.testBit i.val 0≠digit z.val (i.val+1) := by
    decide +kernel
  let x : Fin 8 := ⟨W51.SevenHistory.pack (pad a) 3 0,W51.SevenHistory.packed_bound _ _ _⟩
  obtain ⟨z,pos,safe⟩ := short x
  apply (fails_full 3 a).mpr
  refine ⟨z.val,pos,z.isLt,(mem_survive a).mpr ?_⟩
  intro i on
  have initial (j : Nat) (hj : j<3) :
      W51.ForcedHalf.simulate (digit z.val) (pad a) 0 j =
      W51.ForcedHalf.simulate (digit z.val) x.val.testBit 0 j := by
    change pad a j=x.val.testBit j
    simpa only [x,Nat.zero_add] using (W51.SevenHistory.packed_value (pad a) 3 0 j hj).symm
  have eq := W51.ForcedPrefixes.prefix_local (W51.ForcedHalf.simulate_evolves (digit z.val) (pad a))
    (W51.ForcedHalf.simulate_evolves (digit z.val) x.val.testBit) 3 initial i.val 0 (by have hi:=i.isLt; omega)
  rw [eq]
  exact safe i on

theorem exact_three_all (m : Nat) : Nat.card (FullRows m 3)=(2^m-1)^3-(3*2^m-2) := by
  cases m with
  | zero =>
    letI : IsEmpty (FullRows 0 3) := ⟨fun a => by
      obtain ⟨t,ht,_⟩ := a.property (fun _ => true) (fun _ => rfl) ⟨0,rfl⟩
      omega⟩
    simp
  | succ k =>
    cases k with
    | zero =>
      letI : IsEmpty (FullRows 1 3) := ⟨fun a => no_first_round a.val a.property⟩
      simp
    | succ k => exact exact_three _ (by omega)

#print axioms exact_three_all
#print axioms extra_three
#print axioms exact_three
end W51.ThreePhaseCount
