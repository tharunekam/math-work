import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1
import Owner36CofactorOracle
import Owner36OrbitFold

namespace Owner36Mask
private def emptyRejection (rs : Nat → List Rank) (us : List Nat) : Rejection rs us :=
  ⟨0, by intro i _ hit; simp at hit⟩

private def joinRejection {rs : Nat → List Rank} {us : List Nat}
    (a b : Rejection rs us) : Rejection rs us :=
  ⟨a.mask ||| b.mask, by
    intro i hi atBit
    rw [Nat.testBit_or] at atBit
    rcases Bool.or_eq_true_iff.mp atBit with l|r
    · exact a.sound i hi l
    · exact b.sound i hi r⟩

/-- Stop generating masks as soon as the certified union already covers the cofactor list. -/
private def accumulate {α : Type} {rs : Nat → List Rank} {us : List Nat}
    (full : Nat) (test : α → Option (Rejection rs us)) :
    List α → Rejection rs us → Rejection rs us
  | [],acc => acc
  | a::others,acc =>
    if acc.mask=full then acc else
      match test a with
      | none => accumulate full test others acc
      | some r => accumulate full test others (joinRejection acc r)

def earlyUnion (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) : Rejection rs (o.shape stage n) :=
  let us := o.shape stage n
  let full := 2^us.length-1
  let singles := accumulate full (certifiedSingleton o valid stage n p) xs (emptyRejection rs us)
  if singles.mask = full then singles else
    let pairs := xs.flatMap (fun a => xs.map fun b => (a,b))
    accumulate full (fun (a,b) =>
      if 1 < a.test.period.gcd b.test.period then certifiedPair o valid stage n p a b else none)
      pairs singles

def earlyCovers (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) : Bool :=
  (earlyUnion o valid stage n p xs).mask == 2^(o.shape stage n).length-1

theorem earlyCovers_rejects (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) (h : earlyCovers o valid stage n p xs=true) :
    (o.shape stage n).all (fun u => (mergeRanks [] (rs u)).isNone) = true := by
  let r := earlyUnion o valid stage n p xs
  have full : r.mask = 2^(o.shape stage n).length-1 := beq_iff_eq.mp h
  apply certified_or_closes rs (o.shape stage n) [r]
  simpa [union] using full

end Owner36Mask
namespace A325480Modular
open private remainingChoices checkedRanks prepareTest PreparedTest PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table PreparedTest.mk calculateRank compatibleWith readRank
  stateMask siftMask nextMaskStates candidateMask ownerRemainder checkOwnerSeed ownerSeed
  from OMAReductions.R_oeis_a325480_R1_H3_R2
namespace Cert

private theorem originalRanks_eq_merge (c : Nat) (tests : List PreparedTest) (known : List (Nat × Nat)) :
    checkedRanks c known tests = Owner36Mask.mergeRanks known (tests.map (calculateRank c)) := by
  induction tests generalizing known with
  | nil => rfl
  | cons h ts ih =>
    simp only [checkedRanks, List.map_cons, Owner36Mask.mergeRanks, compatibleWith]
    rw [ih (calculateRank c h :: known)]
    all_goals rfl

private theorem calculateRank_as_class (value : Nat) (test : PreparedTest) :
    calculateRank value test =
      ((PreparedTest.period test),(Owner36Mask.rankClass (PreparedTest.period test) (PreparedTest.table test)
        (((PreparedTest.deltaInverse test)*((value/(PreparedTest.factor test))%(PreparedTest.modulus test)))%(PreparedTest.modulus test))).getD (PreparedTest.period test)) := by
  unfold calculateRank readRank Owner36Mask.rankClass
  dsimp only
  split <;> simp_all

/-- A coset row belongs to the canonical scalar context whenever its underlying
    prepared test belongs to that context and the finite arithmetic guards pass. -/
private theorem original_test_represents (known : Nat) (tests : List PreparedTest)
    (test : PreparedTest) (selected : test ∈ tests)
    (mult representative z : Nat) (modulus_positive : 0<(PreparedTest.modulus test))
    (factor_positive : 0<(PreparedTest.factor test)) (factor_divides : (PreparedTest.factor test) ∣ known)
    (law : Owner36Mask.rowOK mult (PreparedTest.modulus test) (PreparedTest.period test) (PreparedTest.table test) = true)
    (normal : (PreparedTest.deltaInverse test)*(known/(PreparedTest.factor test))%(PreparedTest.modulus test) =
      mult^z*representative%(PreparedTest.modulus test)) :
    Owner36Mask.Represents
      ⟨(PreparedTest.modulus test),(PreparedTest.period test),(PreparedTest.table test),representative,z⟩
      (fun u => tests.map (calculateRank (known*u))) := by
  intro u
  apply List.mem_map.mpr
  refine ⟨test,selected,?_⟩
  rw [calculateRank_as_class]
  have h := Owner36Mask.normalized_scalar known (PreparedTest.factor test) (PreparedTest.deltaInverse test)
    (PreparedTest.modulus test) mult (PreparedTest.period test) (PreparedTest.table test) representative z modulus_positive
    factor_positive factor_divides law normal u
  rw [h]
  rfl


/-- Any successfully normalized original test carries its original-list membership. -/
private def originalMember (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (p known : Nat) (tests : List PreparedTest) (input : {t // t ∈ tests}) :
    Option (Owner36Mask.Member o p (fun u => tests.map (calculateRank (known*u)))) :=
  let t := input.val
  if guard : 0<(PreparedTest.factor t) ∧ (PreparedTest.factor t) ∣ known ∧ 0<(PreparedTest.modulus t) ∧ 0<(PreparedTest.period t) ∧
      ((PreparedTest.period t),(PreparedTest.table t)) = o.rankFields p (PreparedTest.modulus t) then
    let b := (PreparedTest.deltaInverse t)*(known/(PreparedTest.factor t))%(PreparedTest.modulus t)
    match hit : o.normalize p (PreparedTest.modulus t) b with
    | none => none
    | some (r,z) =>
      have norm := proofs.normal p (PreparedTest.modulus t) b r z hit
      have fields := guard.2.2.2.2
      have law : Owner36Mask.rowOK (o.multiplier p (PreparedTest.modulus t)) (PreparedTest.modulus t) (PreparedTest.period t) (PreparedTest.table t) = true := by
        simpa only [← fields] using norm.1
      some ⟨⟨(PreparedTest.modulus t),(PreparedTest.period t),(PreparedTest.table t),r,z⟩,
        original_test_represents known tests t input.property _ _ _ guard.2.2.1
          guard.1 guard.2.1 law norm.2, fields, guard.2.2.2.1, guard.2.2.1⟩
  else none


/-- Each set bit certifies that the original prepared rank checks reject the corresponding cofactor. -/
def rejectedChoices (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (stage n p known : Nat) (tests : List PreparedTest) (us : List Nat) : Nat :=
  if us = o.shape stage n then
    (Owner36Mask.earlyUnion o v stage n p
      (tests.attach.filterMap (originalMember o v p known tests))).mask
  else 0

theorem rejectedChoices_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (stage n p known : Nat) (tests : List PreparedTest) (us : List Nat)
    (i : Nat) (hi : i < us.length)
    (hit : (rejectedChoices o v stage n p known tests us).testBit i = true) :
    checkedRanks (known*us[i]) [] tests = none := by
  unfold rejectedChoices at hit
  split at hit
  · rename_i same
    subst us
    rw [originalRanks_eq_merge]
    apply Option.isNone_iff_eq_none.mp
    apply Owner36Mask.bad_rejects
    exact (Owner36Mask.earlyUnion o v stage n p
      (tests.attach.filterMap (originalMember o v p known tests))).sound i hi hit
  · simp at hit

end Cert
end A325480Modular
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

end Cert
end A325480Modular


namespace Owner36Anchor

/-- Inclusion of finite sets of anchor residues represented by natural numbers. -/
def Sub (a b : Nat) : Prop := ∀ j, a.testBit j = true → b.testBit j = true

theorem sub_refl (a : Nat) : Sub a a := fun _ h => h

theorem sub_trans {a b c : Nat} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun j hj => k j (h j hj)

def push (allowed acc j : Nat) : Nat :=
  if allowed.testBit j then acc ||| (1 <<< j) else acc

private theorem singleBit (i j : Nat) :
    (1 <<< i).testBit j = true ↔ j=i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private theorem pushSpec (allowed acc i j : Nat) :
    (push allowed acc i).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j=i) := by
  unfold push
  split
  · rename_i h
    rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
    constructor
    · rintro (ha|rfl)
      · exact Or.inl ha
      · exact Or.inr ⟨h,rfl⟩
    · rintro (ha|⟨_,e⟩)
      · exact Or.inl ha
      · exact Or.inr e
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (h0|⟨bit,rfl⟩)
      · exact h0
      · exact False.elim (h bit)

theorem scanSpec (allowed : Nat) (xs : List Nat) (acc j : Nat) :
    (xs.foldl (push allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j ∈ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,pushSpec,List.mem_cons]
    grind

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem saturated (allowed : Nat) (xs : List Nat) :
    xs.foldl (push allowed) allowed = allowed := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [scanSpec]
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

/-- The early exit exactly matches the existing candidate-mask fold. -/
def step (allowed acc : Nat) (xs : List Nat) : Nat :=
  if acc=allowed then acc else xs.foldl (push allowed) acc

theorem step_eq (allowed acc : Nat) (xs : List Nat) :
    step allowed acc xs = xs.foldl (push allowed) acc := by
  unfold step
  split
  · rename_i e
    subst acc
    exact (saturated _ _).symm
  · rfl

theorem groupSpec (allowed : Nat) (groups : List (List Nat)) (acc j : Nat) :
    (groups.foldl (step allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨
        (allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs) := by
  induction groups generalizing acc with
  | nil => simp
  | cons xs groups ih =>
    rw [List.foldl_cons,ih,step_eq,scanSpec]
    simp only [List.mem_cons]
    grind

def restrict (groups : List (List Nat)) (allowed : Nat) : Nat :=
  groups.foldl (step allowed) 0

theorem restrictSpec (groups : List (List Nat)) (allowed j : Nat) :
    (restrict groups allowed).testBit j = true ↔
      allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs := by
  simp [restrict,groupSpec]

theorem restrict_sub (groups : List (List Nat)) (a : Nat) : Sub (restrict groups a) a :=
  fun j h => ((restrictSpec _ _ j).mp h).1

theorem restrict_mono (groups : List (List Nat)) {a b : Nat} (h : Sub a b) :
    Sub (restrict groups a) (restrict groups b) := by
  intro j hj
  obtain ⟨bit,present⟩ := (restrictSpec _ _ _).mp hj
  exact (restrictSpec _ _ _).mpr ⟨h j bit,present⟩

/-- A sequence of pivot tests intersects their individual anchor sets. -/
def applyMasks (families : List (List (List Nat))) (a : Nat) : Nat :=
  families.foldl (fun previous groups => restrict groups previous) a

theorem applyMasksSpec (families : List (List (List Nat))) (a j : Nat) :
    (applyMasks families a).testBit j = true ↔ a.testBit j = true ∧
      ∀ groups ∈ families, ∃ xs ∈ groups, j ∈ xs := by
  induction families generalizing a with
  | nil => simp [applyMasks]
  | cons g gs ih =>
    change (applyMasks gs (restrict g a)).testBit j = true ↔ _
    rw [ih,restrictSpec]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hg⟩,tail⟩
      refine ⟨ha,?_⟩
      intro group member
      rcases member with rfl | ht
      · exact hg
      · exact tail group ht
    · rintro ⟨ha,all⟩
      exact ⟨⟨ha,all g (Or.inl rfl)⟩,fun group hg => all group (Or.inr hg)⟩

theorem selectPivots {all chosen : List (List (List Nat))} {a b : Nat}
    (included : ∀ g ∈ chosen, g ∈ all) (allowed : Sub a b) :
    Sub (applyMasks all a) (applyMasks chosen b) := by
  intro j hj
  obtain ⟨ha,full⟩ := (applyMasksSpec _ _ _).mp hj
  exact (applyMasksSpec _ _ _).mpr ⟨allowed j ha,fun g hg => full g (included g hg)⟩

theorem scanCandidates {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && ok x then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      simp [hx, ha, push]

private theorem pushPresent (a k : Nat) (present : a.testBit k = true) :
    a ||| (1 <<< k) = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
  constructor
  · rintro (already|rfl)
    · exact already
    · exact present
  · exact Or.inl

theorem scanFresh {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && !a.testBit (key x) && ok x
      then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      cases hp : acc.testBit (key x) <;> simp [hx, ha, hp, push, pushPresent]

/-- One list of prospective modular anchors for each possible cofactor. -/
def anchorGroup {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (u : α) : List Nat :=
  match ranks u with
  | none => []
  | some r => (orbit.filter (valid r)).map (key u)

/-- The original candidate-mask update, including its early exit. -/
def orbitStep {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) : Nat :=
  if found=allowed then found else
    match ranks u with
    | none => found
    | some r =>
      orbit.foldl (fun acc x =>
        if allowed.testBit (key u x) && !acc.testBit (key u x) && valid r x then acc ||| (1 <<< key u x) else acc) found

theorem orbitStep_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) :
    orbitStep ranks orbit key valid allowed found u =
      step allowed found (anchorGroup ranks orbit key valid u) := by
  by_cases h : found=allowed
  · simp [orbitStep,step,h]
  · cases hr : ranks u with
    | none => simp [orbitStep,step,anchorGroup,h,hr]
    | some r =>
      simp only [orbitStep,step,anchorGroup,if_neg h,hr]
      exact scanFresh _ _ _ _ _

theorem orbitFold_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed : Nat) (us : List α) (acc : Nat) :
    us.foldl (orbitStep ranks orbit key valid allowed) acc =
      (us.map (anchorGroup ranks orbit key valid)).foldl (step allowed) acc := by
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [orbitStep_eq,ih]

theorem restrict_zero (groups : List (List Nat)) : restrict groups 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  simp [restrictSpec]

end Owner36Anchor

namespace Owner36Sparse
open Owner36Anchor

/-- Cofactors whose index has not been eliminated by a certified arithmetic row. -/
def exceptions {α : Type} (xs : List α) (rejected : Nat) : List α :=
  (List.finRange xs.length).filterMap fun i =>
    if rejected.testBit i.val then none else some xs[i.val]

theorem exceptions_full {α : Type} (xs : List α) : exceptions xs (2^xs.length-1) = [] := by
  simp [exceptions,Nat.testBit_two_pow_sub_one]

theorem alive_mem {α β : Type} (xs : List α) (rejected : Nat) (test : α → Option β)
    (bad : ∀ i (hi : i < xs.length), rejected.testBit i = true → test xs[i] = none)
    {u : α} (hu : u ∈ xs) (alive : test u ≠ none) : u ∈ exceptions xs rejected := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hu
  have bit : rejected.testBit i = false := by
    cases b : rejected.testBit i with
    | false => rfl
    | true =>
      have no := bad i hi b
      rw [eq] at no
      exact False.elim (alive no)
  unfold exceptions
  apply List.mem_filterMap.mpr
  refine ⟨⟨i,hi⟩,?_,?_⟩
  · simp
  · simpa [bit] using congrArg some eq

/-- Removing certified failures preserves every possible anchor of the original orbit fold. -/
theorem restrict_to_exceptions {α β γ : Type} (rank : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (fit : β → γ → Bool) (xs : List α) (rejected allowed : Nat)
    (bad : ∀ i (hi : i < xs.length), rejected.testBit i = true → rank xs[i] = none) :
    Sub (restrict (xs.map (anchorGroup rank orbit key fit)) allowed)
        (restrict ((exceptions xs rejected).map (anchorGroup rank orbit key fit)) allowed) := by
  intro a member
  apply (restrictSpec _ _ _).mpr
  obtain ⟨ha,group,hg,has⟩ := (restrictSpec _ _ _).mp member
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  have alive : rank u ≠ none := by
    intro h
    simp [anchorGroup,h] at has
  exact ⟨ha,_,List.mem_map.mpr ⟨u,alive_mem xs rejected rank bad hu alive,rfl⟩,has⟩

end Owner36Sparse
namespace A325480Modular

open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table PreparedTest.mk calculateRank
  cachedTable A325480Modular.period setAnchor from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace AnchorCertificate
open Owner36Anchor

private abbrev State := List (Nat × Int)

private def knownPart (state : State) (pivot : Nat × Int) : Nat :=
  ((state.filter (fun a => a.1 != pivot.1)).map
    (fun (q,y) => q^(pivot.2-y).natAbs.factorization q)).prod

private def testsAt (N : Nat) (state : State) (pivot : Nat × Int) : List PreparedTest :=
  (state.filter (fun a => a.1 != pivot.1)).filterMap
    (fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))

private def anchorPeriod (p : Nat) : Nat :=
  match cachedTable p 47 with
  | some (_,t,_) => t
  | none => A325480Modular.period p 47

private def anchorOrbit (p : Nat) : List (Nat × Nat) :=
  (List.range (anchorPeriod p)).map (fun e => (e,p^e % 47))

private def rankFit (T : Nat) (ranks : List (Nat × Nat)) (point : Nat × Nat) : Bool :=
  ranks.all fun (t,r) => point.1 % T.gcd t == r % T.gcd t

private def residue (state : State) (pivot : Nat × Int) (u : Nat) (point : Nat × Nat) : Nat :=
  (((point.2 * (knownPart state pivot * u % 47) : Nat) : Int) - pivot.2) % 47 |>.toNat

private def listsAt (N : Nat) (state : State) (pivot : Nat × Int) (unknown : List Nat) :=
  unknown.map (anchorGroup
    (fun u => checkedRanks (knownPart state pivot*u) [] (testsAt N state pivot))
    (anchorOrbit pivot.1) (residue state pivot) (rankFit (anchorPeriod pivot.1)))

private theorem candidate_eq (N : Nat) (state : State) (pivot : Nat × Int)
    (unknown : List Nat) (allowed : Nat) :
    candidateMask N state pivot unknown allowed = restrict (listsAt N state pivot unknown) allowed :=
by
  let check := fun u : Nat => checkedRanks (knownPart state pivot*u) [] (testsAt N state pivot)
  have fold := orbitFold_eq check (anchorOrbit pivot.1) (residue state pivot)
    (rankFit (anchorPeriod pivot.1)) allowed unknown 0
  change _ = (unknown.map (anchorGroup check (anchorOrbit pivot.1) (residue state pivot)
    (rankFit (anchorPeriod pivot.1)))).foldl (step allowed) 0
  rw [← fold]
  unfold candidateMask
  apply congrArg (fun f : Nat → Nat → Nat => unknown.foldl f 0)
  funext found u
  unfold orbitStep
  dsimp only
  split
  · rfl
  · cases h : check u with
    | none =>
      dsimp only [check, knownPart, testsAt] at h
      rw [h]
    | some rs =>
      dsimp only [check, knownPart, testsAt] at h
      rw [h]
      apply congrArg (fun f : Nat → (Nat × Nat) → Nat => (anchorOrbit pivot.1).foldl f found)
      funext acc pair
      cases pair
      rfl

private def familiesAt (N : Nat) (s : State) (rem : List Nat) (pivot : Nat × Int) :=
  listsAt N s pivot (remainingChoices N s pivot.2 rem)

private def partialMask (N : Nat) (s : State) (rem : List Nat) (pivots : State) (a : Nat) :=
  pivots.foldl (fun mask p => if mask=0 then 0 else
    candidateMask N s p (remainingChoices N s p.2 rem) mask) a

private theorem partial_eq (N : Nat) (s : State) (rem : List Nat) (ps : State) (a : Nat) :
    partialMask N s rem ps a = applyMasks (ps.map (familiesAt N s rem)) a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have hp : (if a=0 then 0 else candidateMask N s p (remainingChoices N s p.2 rem) a) =
        restrict (familiesAt N s rem p) a := by
      by_cases h : a=0
      · simp [h,restrict_zero]
      · simp [h,candidate_eq,familiesAt]
    change partialMask N s rem ps _ = applyMasks (ps.map (familiesAt N s rem)) _
    dsimp only
    rw [hp]
    exact ih _

private theorem full_sub_selected (N : Nat) (s : State) (rem : List Nat) (chosen : State)
    (members : ∀ p ∈ chosen, p ∈ s) {a b : Nat} (hab : Sub a b) :
    Sub (stateMask N s rem a) (partialMask N s rem chosen b) := by
  change Sub (partialMask N s rem s a) (partialMask N s rem chosen b)
  rw [partial_eq,partial_eq]
  apply selectPivots _ hab
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨p,members p hp,rfl⟩

private def choosePivots {α : Type} : List α → Nat → List α
  | [], _ => []
  | x :: xs, c =>
    let rest := choosePivots xs (c/2)
    if c%2=1 then x :: rest else rest

private theorem choose_mem {α : Type} (xs : List α) (c : Nat) :
    ∀ p ∈ choosePivots xs c, p ∈ xs := by
  induction xs generalizing c with
  | nil => simp [choosePivots]
  | cons x xs ih =>
    intro p hp
    by_cases active : c%2=1
    · simp only [choosePivots,if_pos active,List.mem_cons] at hp
      rcases hp with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · simp only [choosePivots,if_neg active] at hp
      exact List.mem_cons_of_mem _ (ih _ _ hp)

private def cofactorWord (N : Nat) (s : State) (p : Nat × Int) (u : Nat) : Nat :=
  let value := knownPart s p*u
  match checkedRanks value [] (testsAt N s p) with
  | none => 0
  | some rs =>
    let c := value%47
    let bits := Owner36OrbitWords.intersectRanks p.1 c (Owner36OrbitWords.period47 p.1)
      rs (Owner36OrbitWords.word p.1 c 1 0)
    Owner36OrbitWords.rotate47 bits (p.2%47).toNat

private def wordCandidate (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) : Nat :=
  if p.1 ∈ Owner36OrbitWords.owners ∧ anchorPeriod p.1=Owner36OrbitWords.period47 p.1 then
    Owner36OrbitWords.joinWords allowed (cofactorWord N s p) xs 0
  else candidateMask N s p xs allowed

private theorem wordCandidate_sound (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) :
    Sub (candidateMask N s p xs allowed) (wordCandidate N s p xs allowed) := by
  unfold wordCandidate
  split
  · rename_i known
    obtain ⟨owner,periodEq⟩ := known
    rw [candidate_eq]
    intro a included
    obtain ⟨live,g,hg,has⟩ := (restrictSpec _ _ _).mp included
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    apply Owner36OrbitWords.join_contains (cofactorWord N s p) xs u hu live _ 0
    cases hr : checkedRanks (knownPart s p*u) [] (testsAt N s p) with
    | none => simp [anchorGroup,hr] at has
    | some rs =>
      simp only [anchorGroup,hr] at has
      obtain ⟨pt,hpt,eq⟩ := List.mem_map.mp has
      obtain ⟨mem,fit⟩ := List.mem_filter.mp hpt
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      have bound := List.mem_range.mp he
      rw [periodEq] at bound
      have fits (t r : Nat) (inside : (t,r) ∈ rs) :
          e%(Owner36OrbitWords.period47 p.1).gcd t = r%(Owner36OrbitWords.period47 p.1).gcd t := by
        rw [← periodEq]
        exact beq_iff_eq.mp (List.all_eq_true.mp fit (t,r) inside)
      let c := (knownPart s p*u)%47
      have hc : c<47 := Nat.mod_lt _ (by decide)
      have initial : (Owner36OrbitWords.word p.1 c 1 0).testBit (((p.1^e%47)*c)%47)=true := by
        simpa only [Nat.mod_one] using Owner36OrbitWords.word_mem owner hc
          (show 1 ∈ Owner36OrbitWords.divisors by decide) bound
      have full := Owner36OrbitWords.intersect_contains rs owner hc bound initial fits
      rw [←eq]
      simp only [cofactorWord,hr]
      unfold residue
      dsimp only
      rw [Owner36OrbitWords.translated_index]
      exact Owner36OrbitWords.rotate_contains _ _ _ (by omega) (Nat.mod_lt _ (by decide)) full
  · exact sub_refl _

private def sparsePivot (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (p : Nat × Int) (allowed : Nat) : Nat :=
  if allowed = 0 then 0 else
    let us := remainingChoices N s p.2 rem
    let reject := A325480Modular.Cert.rejectedChoices o v s.length us.length p.1
      (knownPart s p) (testsAt N s p) us
    if reject = 2^us.length-1 then 0 else
      wordCandidate N s p (Owner36Sparse.exceptions us reject) allowed

private theorem sparsePivot_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (p : Nat × Int) {a b : Nat} (hab : Sub a b) :
    Sub (restrict (familiesAt N s rem p) a) (sparsePivot o v N s rem p b) := by
  let us := remainingChoices N s p.2 rem
  let rejected := A325480Modular.Cert.rejectedChoices o v s.length us.length p.1
    (knownPart s p) (testsAt N s p) us
  have bad (i : Nat) (hi : i < us.length) (hit : rejected.testBit i = true) :
      checkedRanks (knownPart s p * us[i]) [] (testsAt N s p) = none :=
    A325480Modular.Cert.rejectedChoices_sound o v _ _ _ _ _ _ i hi hit
  have reduced := Owner36Sparse.restrict_to_exceptions
    (fun u => checkedRanks (knownPart s p*u) [] (testsAt N s p)) (anchorOrbit p.1)
    (residue s p) (rankFit (anchorPeriod p.1)) us rejected b bad
  apply sub_trans (restrict_mono _ hab)
  unfold sparsePivot
  split
  · rename_i zero
    simpa [zero] using restrict_sub (familiesAt N s rem p) b
  · change Sub (restrict (listsAt N s p us) b)
        (if rejected = 2^us.length-1 then 0 else
          wordCandidate N s p (Owner36Sparse.exceptions us rejected) b)
    split
    · rename_i full
      have empty := Owner36Sparse.exceptions_full us
      rw [full,empty] at reduced
      exact reduced
    · apply sub_trans _ (wordCandidate_sound N s p _ b)
      rw [candidate_eq]
      exact reduced

private def sparsePivots (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (ps : State) (b : Nat) : Nat :=
  ps.foldl (fun mask p => sparsePivot o v N s rem p mask) b

private theorem sparsePivots_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (ps : State) {a b : Nat} (hab : Sub a b) :
    Sub (applyMasks (ps.map (familiesAt N s rem)) a) (sparsePivots o v N s rem ps b) := by
  induction ps generalizing a b with
  | nil => exact hab
  | cons p ps ih => exact ih (sparsePivot_sound o v N s rem p hab)

class LookupSource where
  oracle : Owner36Mask.Oracle
  authentic : Owner36Mask.Authentic oracle

variable [lookupData : LookupSource]

private def projected (N : Nat) (s : State) (rem : List Nat) (allowed code : Nat) :=
  sparsePivots lookupData.oracle lookupData.authentic
    N s rem (choosePivots s code) allowed

private theorem projected_sound (N : Nat) (s : State) (rem : List Nat)
    (code : Nat) {a upper : Nat} (h : Sub a upper) :
    Sub (stateMask N s rem a) (projected N s rem upper code) := by
  apply sub_trans (full_sub_selected N s rem _ (choose_mem s code) h)
  rw [partial_eq]
  exact sparsePivots_sound _ _ _ _ _ _ (sub_refl _)

end AnchorCertificate
end A325480Modular
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace AnchorCertificate
open Owner36Anchor A325480Modular.Cert

variable [lookupData : LookupSource]

omit lookupData in
private theorem empty_of_sub {a : Nat} (h : Sub a 0) : a=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases ht : a.testBit j with
  | false => simp
  | true => have := h j ht; simp at this

private def DoneUnder (N : Nat) (rem : List Nat) (s : State) (upper : Nat) : Prop :=
  ∀ actual, Sub actual upper → stateMask N s rem actual = 0 ∨
    siftMask N rem [(s,stateMask N s rem actual)] = []

omit lookupData in
private theorem expandUnder {N p : Nat} {rem : List Nat} {s : State} {b upper : Nat}
    (h : ∀ x ∈ offsets N, valid N s x = true → DoneUnder N rem ((p,x) :: s) upper)
    (hb : Sub b upper) : siftMask N (p :: rem) [(s,b)] = [] := by
  rw [siftMask_cons,siftMask_split]
  intro t ht
  simp only [nextMaskStates,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b hb with zero | done
      · exact absurd zero hne
      · exact done
  · cases hx2

def nextChoice (c : Nat) : Nat × Nat :=
  (if c % 2 < 1 then (4,c/2) else (if c % 4 < 2 then (if c % 8 < 4 then (if c % 16 < 8 then (16,c/16) else (if c % 32 < 16 then (if c % 64 < 32 then (if c % 128 < 64 then (7,c/128) else (13,c/128)) else (9,c/64)) else (if c % 64 < 32 then (if c % 128 < 64 then (if c % 256 < 128 then (10,c/256) else (if c % 512 < 256 then (if c % 1024 < 512 then (11,c/1024) else (if c % 2048 < 1024 then (if c % 4096 < 2048 then (24,c/4096) else (15,c/4096)) else (3,c/2048))) else (14,c/512))) else (6,c/128)) else (5,c/64)))) else (1,c/8)) else (if c % 8 < 4 then (if c % 16 < 8 then (12,c/16) else (2,c/16)) else (8,c/8))))

def choice (c : Nat) : Nat := (nextChoice c).1

def advance (c : Nat) : Nat := (nextChoice c).2


/-- Each token selects the pivots needed to bound this node. -/
private def checkUnder (N : Nat) : List Nat → State → Nat → Nat → Option Nat
  | [], s, upper, stream =>
    if projected N s [] upper (choice stream)=0 then some (advance stream) else none
  | p::rem, s, upper, stream =>
    let bound := projected N s (p::rem) upper (choice stream)
    if bound=0 then some (advance stream) else
      chkKids N p (fun child data => checkUnder N rem child bound data) s (offsets N) (advance stream)

private theorem checkUnder_sound (N : Nat) : ∀ (rem : List Nat) (s : State)
    (upper stream tail : Nat), checkUnder N rem s upper stream = some tail →
    DoneUnder N rem s upper
  | [], s, upper, stream, tail, h => by
    rw [checkUnder] at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s [] (choice stream) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · cases h
  | p::rem, s, upper, stream, tail, h => by
    rw [checkUnder] at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s (p::rem) (choice stream) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · intro actual bound
      apply Or.inr
      apply expandUnder _ (projected_sound N s (p::rem) (choice stream) bound)
      exact chkKids_sound (fun child data tail hchild =>
        checkUnder_sound N rem child _ data tail hchild) _ _ _ h

private def checkSpan (N p : Nat) (rem : List Nat) (i lo hi c : Nat) : Bool :=
  (chkKids N p (fun s data => checkUnder N rem s (2^47-1) data) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : Nat) => (j : Int)-((N-1 : Nat) : Int)) c).isSome

private def span (N p : Nat) (rem : List Nat) (i lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : Int)-((N-1 : Nat) : Int)) = true →
    DoneUnder N rem ((p,(j : Int)-((N-1 : Nat) : Int)) :: seedSt N i) (2^47-1)

private theorem span_of {N p : Nat} {rem : List Nat} {i lo hi c : Nat}
    (h : checkSpan N p rem i lo hi c = true) : span N p rem i lo hi := by
  intro j lh hh hv
  obtain ⟨tail,ht⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s d e he => checkUnder_sound N rem s _ d e he) _ _ _ ht _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨lh,by omega⟩,rfl⟩) hv

omit lookupData in
private theorem span_append {N p : Nat} {rem : List Nat} {i lo mid hi : Nat}
    (a : span N p rem i lo mid) (b : span N p rem i mid hi) : span N p rem i lo hi := by
  intro j low high hv
  by_cases h : j < mid
  · exact a j low h hv
  · exact b j (by omega) high hv

omit lookupData in
private theorem finishSeed {N p : Nat} {rem : List Nat} {i : Nat}
    (order : ownerRemainder N = p::rem) (all : span N p rem i 0 (2*N-1)) :
    checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases zero : (i : Int)-((N-1 : Nat) : Int) = 0
  · simp only [zero,if_true,siftMask_nil,List.isEmpty_nil]
  · simp only [zero,if_false]
    rw [order]
    have every (x : Int) (hx : x ∈ offsets N) (hv : valid N (seedSt N i) x = true) :
        DoneUnder N rem ((p,x) :: seedSt N i) (2^47-1) := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact all j (Nat.zero_le _) (List.mem_range.mp hj) hv
    exact List.isEmpty_iff.mpr (expandUnder every (sub_refl _))

end AnchorCertificate
end A325480Modular

namespace A325480Modular.AnchorCertificate

variable [lookupData : LookupSource]

def checkBlock (i lo hi code : Nat) : Bool :=
  checkSpan 36 23 [11,13,5,7,17,19,29,31] i lo hi code

def Covered (i lo hi : Nat) : Prop := span 36 23 [11,13,5,7,17,19,29,31] i lo hi

theorem block_of {i lo hi code : Nat} (h : checkBlock i lo hi code=true) : Covered i lo hi :=
  span_of h

omit lookupData in
theorem combineBlocks {i lo m hi : Nat} (left : Covered i lo m) (right : Covered i m hi) :
    Covered i lo hi := span_append left right

open private checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

omit lookupData in
theorem seed_of {i : Nat} (h : Covered i 0 71) : checkOwnerSeed 36 i = true :=
  finishSeed (by decide) h

end A325480Modular.AnchorCertificate
