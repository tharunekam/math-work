import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1
import Owner36InheritedAuthenticator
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
open private remainingChoices checkedRanks prepareTest PreparedTest calculateRank compatibleWith readRank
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
      (test.period,(Owner36Mask.rankClass test.period test.table
        ((test.deltaInverse*((value/test.factor)%test.modulus))%test.modulus)).getD test.period) := by
  unfold calculateRank readRank Owner36Mask.rankClass
  dsimp only
  split <;> simp_all

/-- A coset row belongs to the canonical scalar context whenever its underlying
    prepared test belongs to that context and the finite arithmetic guards pass. -/
private theorem original_test_represents (known : Nat) (tests : List PreparedTest)
    (test : PreparedTest) (selected : test ∈ tests)
    (mult representative z : Nat) (modulus_positive : 0<test.modulus)
    (factor_positive : 0<test.factor) (factor_divides : test.factor ∣ known)
    (law : Owner36Mask.rowOK mult test.modulus test.period test.table = true)
    (normal : test.deltaInverse*(known/test.factor)%test.modulus =
      mult^z*representative%test.modulus) :
    Owner36Mask.Represents
      ⟨test.modulus,test.period,test.table,representative,z⟩
      (fun u => tests.map (calculateRank (known*u))) := by
  intro u
  apply List.mem_map.mpr
  refine ⟨test,selected,?_⟩
  rw [calculateRank_as_class]
  have h := Owner36Mask.normalized_scalar known test.factor test.deltaInverse
    test.modulus mult test.period test.table representative z modulus_positive
    factor_positive factor_divides law normal u
  rw [h]
  rfl


/-- Any successfully normalized original test carries its original-list membership. -/
private def originalMember (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (p known : Nat) (tests : List PreparedTest) (input : {t // t ∈ tests}) :
    Option (Owner36Mask.Member o p (fun u => tests.map (calculateRank (known*u)))) :=
  let t := input.val
  if guard : 0<t.factor ∧ t.factor ∣ known ∧ 0<t.modulus ∧ 0<t.period ∧
      (t.period,t.table) = o.rankFields p t.modulus then
    let b := t.deltaInverse*(known/t.factor)%t.modulus
    match hit : o.normalize p t.modulus b with
    | none => none
    | some (r,z) =>
      have norm := proofs.normal p t.modulus b r z hit
      have fields := guard.2.2.2.2
      have law : Owner36Mask.rowOK (o.multiplier p t.modulus) t.modulus t.period t.table = true := by
        simpa only [← fields] using norm.1
      some ⟨⟨t.modulus,t.period,t.table,r,z⟩,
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
  tablesFor divisorChoices remainingGap candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  cachedTable period setAnchor from OMAReductions.R_oeis_a325480_R1_H3_R2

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
  | none => period p 47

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

private def parameters : Nat → Nat
  | 2 => 0xb10001044200082110001004020801f1000103c20008351000101c10010131000101420008291000100c08020271000100c200083d10001034100101b10001064200083110001004040402f1000105c20008051000102c10010231000103420008391000100408020371000102c200080d10001004100102b10001004200080110001000000003f1000107c20008151000103c10010331000105420008091000101c08020071000104c200081d10001014100103b1000102420008111000100c040400f1000101c20008251000100c10010031000107420008191000101408020171000106c200082d10001024100100b10001044200082110001004020801f1000103c200083510001
  | 3 => 0x2c1440107c510040506c0309851004221440104c1b00c0e144010dc510040100c1b0d4510040d144010441b00c4a14401118510040406c03134510044014401014090243e14401130510040b06c0307451004191440101c1b00c3b1440112451004010240911c510043a144010381b00c41144010f4510040106c030a45100401144010000000050144010a0510041a06c030505100410144010341b00c17144010285100408024090205100416144010501b00c38144010d0510041006c03014510041314401010090241114401010510041706c0302c5100407144010281b00c4414401070510040200c1b0685100443144010201b00c2f144010ac510041606c030c8510042514401
  | 5 => 0x12064051c87d004481f4010ac7d004791f40105419014451f40110c7d004581f4011947d004010141918c7d004571f4011b07d004061f40104c190144f1f40101c7d004671f4011587d00411064050247d0044d1f4011247d0045b1f401034190140e1f4010bc7d004121f4010547d00401064051787d0042a1f4010fc7d004011f401000000007c1f4010f87d004531f40107c7d00418064051a07d0046b1f4011387d0046f1f40103019014221f4010d07d004301f4011d07d004080640509c7d004161f4011d87d0042e1f40101819014771f4010447d004261f4010687d00404014190607d004251f4010e87d004381f40101019014041f4011487d004351f40102c7d0040706405
  | 7 => 0x301c0703431004030c40105c31004130c40104831004160c4010080701c140c40104431004020c4010bc31004200c401074310040501c0706c310041f0c401078310041a0c4010b831004240c4010100701c220c4010b431004090c401014310040b0c4010ac310040101c070a4310040a0c40109431004210c40106431004010c40100000000300c40106031004100c40103031004270c401020310040601c0701831004260c4010b031004280c401010310040f0c40100c0701c0d0c40100c31004170c40104c31004120c401058310040201c0705031004110c401008310042f0c401080310041d0c4010140701c1b0c40107c310041e0c401068310042e0c401090310040401c07
  | 11 => 0x531e401164790040402c0b15c79004521e4011d479004601e40103479004091e401038790045c1e4011d079004641e4010180b02c621e4011cc79004331e40112879004391e4010d479004711e401068790041c1e4011bc790040102c0b1b4790041b1e4011a879004341e40119479004611e40116c79004511e4010f479004011e40100000000781e4010f079004281e40107879004181e40105079004451e40103c790045e1e401030790040a02c0b028790045d1e40117c79004081e40111079004401e4010bc79004461e40101879004171e4010140b02c151e401014790041d1e4011ac79004701e4011b079004191e40101079004271e401088790040702c0b08079004261e401
  | 13 => 0x1d2a401014a9004292a401094a90043c2a4010f8a9004232a40128ca9004902a40101c0d0348e2a401288a9004932a401248a9004a12a401174a9004592a4010bca90040a2a401128a90047c2a401274a9004010340d26ca90047b2a401044a90045e2a401250a9004912a401234a9004222a4011fca9004712a401154a9004012a40100000000a82a401150a9004382a4010a8a9004872a401070a9004182a401054a90044b2a401260a90042e2a401038a90040c0340d030a90042d2a40117ca90049f2a4011e8a9004502a401130a9004082a40105ca9004162a40101ca90041b2a4010180d034192a401018a9004862a4011aca90046d2a401210a9004802a401290a90048c2a401
  | 17 => 0x1004840102411044fe48401461210041c484011a9210040a4840107d21004b6484012f521004b94840145521004584840117121004ea4840127d21004d54840144521004010441143d21004d4484010f921004594840142521004b8484010752100501484013f5210047c484013c5210043a4840136521004c14840124521004014840100000001204840124121004604840112121004e7484010c121004a54840109121004204840141121004694840106121004c84840138d210044d48401049210041004411041210044c4840120921004374840131521004c948401031210046848401191210046b484014092100517484012dd210050548401025210042348401020110442148401
  | 19 => 0xc45a40137d69004ba5a40113d69004c65a40157569004f95a4013d5690046b5a4011f569004825a401569690049d5a40145d69004565a40155d690040104c1355569004555a40127969005515a40120569004fa5a40152d69004c55a40151569005415a4014f169005025a4014b569005215a40143d69004f15a4012d569004015a40100000001685a4012d169004785a40116969004485a4010f169004675a4010b569004285a40109169004a45a401079690046f5a4013a169004185a40132d69005145a401051690041204c1304969005135a40114969004cc5a40103d69004e75a4013b169004fe5a4011d169004705a40103169004a35a40146969004af5a40122969004a55a401
  | 23 => 0x189844016161100601844013e211005008440130a11004498440159e110046284401752110047f844017ee110040105c177e6110047e8440148e110056a8440124e11004f9844017c21100584844012f611005978440179611005e1844010d611005268440173e110057a844016e6110046a8440163611005618440142611004018440100000002108440142211004b08440121211005a78440116211004978440110a11004eb844017721100430844010b2110047a84401552110048d844010861100518844015fa11004a7844013ba110059384401062110041605c1705a1100592844010f611005af844012aa11005c88440153e110051184401466110041084401232110048884401
  | 29 => 0x331d240175b4900433d24012e34900670d2401cb749004010741dcaf490066fd2401ba349005d7d2401c9b4900500d24017c74900721d2401c7f4900698d240180b4900463d24015c34900711d2401c374900687d2401c0f4900499d2401bd749004bbd2401b8349006d1d2401af749006a1d24019df4900631d24016974900401d24010000000348d24016934900518d240134b49004a8d24012334900478d24011a7490068ed240115349006b0d240111b49004c2d24010f34900438d240176749006e6d240151f49004b1d24010ab4900428d24015634900649d240108f4900572d240118749004dad240107b490041c0741d07349004d9d2401a474900716d24015cf4900418d2401
  | 31 => 0x293f04016a3c1004e9f0401e8fc10040107c1fe87c1004e8f040119fc1004b2f0401097c10055af0401e67c100649f0401cfbc10070af0401e47c10065ff040142fc100750f0401e17c100781f040133bc10044af0401dc7c1006bbf0401d87c100616f0401d27c10059cf0401c87c100701f0401b47c100681f0401787c100401f040100000003c0f0401783c100540f04013c3c1004c0f0401283c100625f04011e3c1005abf0401183c100506f0401143c100777f0401bcfc100440f04010f3c100471f0401adbc100562f04010c3c1004b7f040120fc100578f04010a3c100667f0401e73c10070ff0401d6bc1006d9f0401083c10041e07c1f07bc1006d8f0401867c10052ef0401
  | _ => 0

private def rankIndex : Nat → Nat → Nat
  | 2, modulus => match modulus with
    | 3 => 0
    | 5 => 1
    | 7 => 2
    | 9 => 3
    | 11 => 4
    | 13 => 5
    | 17 => 6
    | 19 => 7
    | 23 => 8
    | 25 => 9
    | 27 => 10
    | 29 => 11
    | 31 => 12
    | 49 => 15
    | 81 => 16
    | 121 => 17
    | 125 => 18
    | 169 => 19
    | 289 => 20
    | 361 => 21
    | 529 => 22
    | 841 => 23
    | 961 => 24
    | _ => 255
  | 3, modulus => match modulus with
    | 2 => 0
    | 4 => 1
    | 5 => 2
    | 7 => 3
    | 8 => 4
    | 11 => 5
    | 13 => 6
    | 16 => 7
    | 17 => 8
    | 19 => 9
    | 23 => 10
    | 25 => 11
    | 29 => 12
    | 31 => 13
    | 32 => 14
    | 49 => 17
    | 64 => 18
    | 121 => 19
    | 125 => 20
    | 169 => 21
    | 289 => 22
    | 361 => 23
    | 529 => 24
    | 841 => 25
    | 961 => 26
    | _ => 255
  | 23, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 11, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 125 => 22
    | 169 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 13, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 5, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 7 => 3
    | 8 => 4
    | 9 => 5
    | 11 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 27 => 12
    | 29 => 13
    | 31 => 14
    | 32 => 15
    | 49 => 18
    | 64 => 19
    | 81 => 20
    | 121 => 21
    | 169 => 22
    | 289 => 23
    | 361 => 24
    | 529 => 25
    | 841 => 26
    | 961 => 27
    | _ => 255
  | 7, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 8 => 4
    | 9 => 5
    | 11 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 64 => 19
    | 81 => 20
    | 121 => 21
    | 125 => 22
    | 169 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 17, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 19, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 29, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 23 => 12
    | 25 => 13
    | 27 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 529 => 27
    | 961 => 28
    | _ => 255
  | 31, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 23 => 12
    | 25 => 13
    | 27 => 14
    | 29 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 529 => 27
    | 841 => 28
    | _ => 255
  | _, _ => 255

private def rankTable (p m : Nat) : Nat × Nat :=
  let entry := (tablesFor p).getD (rankIndex p m) (0,0,0)
  entry.2

private def options : Nat → Nat → List Nat
  | 3, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 10 then [1, 7, 5, 35]
    else if gap ≤ 12 then [1, 7, 5, 35, 11, 77, 55, 385]
    else if gap ≤ 16 then [1, 7, 5, 35, 13, 91, 65, 455, 11, 77, 55, 385, 143, 1001, 715, 5005]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595, 13, 221, 91, 1547, 65, 1105, 455, 7735, 11, 187, 77, 1309, 55, 935, 385, 6545, 143, 2431, 1001, 17017, 715, 12155, 5005, 85085]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 11, 209, 187, 3553, 77, 1463, 1309, 24871, 55, 1045, 935, 17765, 385, 7315, 6545, 124355, 143, 2717, 2431, 46189, 1001, 19019, 17017, 323323, 715, 13585, 12155, 230945, 5005, 95095, 85085, 1616615]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 325, 6175, 5525, 104975, 2275, 43225, 38675, 734825, 11, 209, 187, 3553, 77, 1463, 1309, 24871, 55, 1045, 935, 17765, 385, 7315, 6545, 124355, 275, 5225, 4675, 88825, 1925, 36575, 32725, 621775, 143, 2717, 2431, 46189, 1001, 19019, 17017, 323323, 715, 13585, 12155, 230945, 5005, 95095, 85085, 1616615, 3575, 67925, 60775, 1154725, 25025, 475475, 425425, 8083075]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225, 13, 377, 247, 7163, 221, 6409, 4199, 121771, 91, 2639, 1729, 50141, 1547, 44863, 29393, 852397, 65, 1885, 1235, 35815, 1105, 32045, 20995, 608855, 455, 13195, 8645, 250705, 7735, 224315, 146965, 4261985, 325, 9425, 6175, 179075, 5525, 160225, 104975, 3044275, 2275, 65975, 43225, 1253525, 38675, 1121575, 734825, 21309925, 11, 319, 209, 6061, 187, 5423, 3553, 103037, 77, 2233, 1463, 42427, 1309, 37961, 24871, 721259, 55, 1595, 1045, 30305, 935, 27115, 17765, 515185, 385, 11165, 7315, 212135, 6545, 189805, 124355, 3606295, 275, 7975, 5225, 151525, 4675, 135575, 88825, 2575925, 1925, 55825, 36575, 1060675, 32725, 949025, 621775, 18031475, 143, 4147, 2717, 78793, 2431, 70499, 46189, 1339481, 1001, 29029, 19019, 551551, 17017, 493493, 323323, 9376367, 715, 20735, 13585, 393965, 12155, 352495, 230945, 6697405, 5005, 145145, 95095, 2757755, 85085, 2467465, 1616615, 46881835, 3575, 103675, 67925, 1969825, 60775, 1762475, 1154725, 33487025, 25025, 725725, 475475, 13788775, 425425, 12337325, 8083075, 234409175]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975, 13, 403, 377, 11687, 247, 7657, 7163, 222053, 221, 6851, 6409, 198679, 4199, 130169, 121771, 3774901, 91, 2821, 2639, 81809, 1729, 53599, 50141, 1554371, 1547, 47957, 44863, 1390753, 29393, 911183, 852397, 26424307, 65, 2015, 1885, 58435, 1235, 38285, 35815, 1110265, 1105, 34255, 32045, 993395, 20995, 650845, 608855, 18874505, 455, 14105, 13195, 409045, 8645, 267995, 250705, 7771855, 7735, 239785, 224315, 6953765, 146965, 4555915, 4261985, 132121535, 325, 10075, 9425, 292175, 6175, 191425, 179075, 5551325, 5525, 171275, 160225, 4966975, 104975, 3254225, 3044275, 94372525, 2275, 70525, 65975, 2045225, 43225, 1339975, 1253525, 38859275, 38675, 1198925, 1121575, 34768825, 734825, 22779575, 21309925, 660607675, 11, 341, 319, 9889, 209, 6479, 6061, 187891, 187, 5797, 5423, 168113, 3553, 110143, 103037, 3194147, 77, 2387, 2233, 69223, 1463, 45353, 42427, 1315237, 1309, 40579, 37961, 1176791, 24871, 771001, 721259, 22359029, 55, 1705, 1595, 49445, 1045, 32395, 30305, 939455, 935, 28985, 27115, 840565, 17765, 550715, 515185, 15970735, 385, 11935, 11165, 346115, 7315, 226765, 212135, 6576185, 6545, 202895, 189805, 5883955, 124355, 3855005, 3606295, 111795145, 275, 8525, 7975, 247225, 5225, 161975, 151525, 4697275, 4675, 144925, 135575, 4202825, 88825, 2753575, 2575925, 79853675, 1925, 59675, 55825, 1730575, 36575, 1133825, 1060675, 32880925, 32725, 1014475, 949025, 29419775, 621775, 19275025, 18031475, 558975725, 143, 4433, 4147, 128557, 2717, 84227, 78793, 2442583, 2431, 75361, 70499, 2185469, 46189, 1431859, 1339481, 41523911, 1001, 31031, 29029, 899899, 19019, 589589, 551551, 17098081, 17017, 527527, 493493, 15298283, 323323, 10023013, 9376367, 290667377, 715, 22165, 20735, 642785, 13585, 421135, 393965, 12212915, 12155, 376805, 352495, 10927345, 230945, 7159295, 6697405, 207619555, 5005, 155155, 145145, 4499495, 95095, 2947945, 2757755, 85490405, 85085, 2637635, 2467465, 76491415, 1616615, 50115065, 46881835, 1453336885, 3575, 110825, 103675, 3213925, 67925, 2105675, 1969825, 61064575, 60775, 1884025, 1762475, 54636725, 1154725, 35796475, 33487025, 1038097775, 25025, 775775, 725725, 22497475, 475475, 14739725, 13788775, 427452025, 425425, 13188175, 12337325, 382457075, 8083075, 250575325, 234409175, 7266684425]
  | 4, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 12 then [1, 7, 5, 35]
    else if gap ≤ 16 then [1, 7, 5, 35, 13, 91, 65, 455]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595, 13, 221, 91, 1547, 65, 1105, 455, 7735]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 325, 6175, 5525, 104975, 2275, 43225, 38675, 734825]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225, 13, 377, 247, 7163, 221, 6409, 4199, 121771, 91, 2639, 1729, 50141, 1547, 44863, 29393, 852397, 65, 1885, 1235, 35815, 1105, 32045, 20995, 608855, 455, 13195, 8645, 250705, 7735, 224315, 146965, 4261985, 325, 9425, 6175, 179075, 5525, 160225, 104975, 3044275, 2275, 65975, 43225, 1253525, 38675, 1121575, 734825, 21309925]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975, 13, 403, 377, 11687, 247, 7657, 7163, 222053, 221, 6851, 6409, 198679, 4199, 130169, 121771, 3774901, 91, 2821, 2639, 81809, 1729, 53599, 50141, 1554371, 1547, 47957, 44863, 1390753, 29393, 911183, 852397, 26424307, 65, 2015, 1885, 58435, 1235, 38285, 35815, 1110265, 1105, 34255, 32045, 993395, 20995, 650845, 608855, 18874505, 455, 14105, 13195, 409045, 8645, 267995, 250705, 7771855, 7735, 239785, 224315, 6953765, 146965, 4555915, 4261985, 132121535, 325, 10075, 9425, 292175, 6175, 191425, 179075, 5551325, 5525, 171275, 160225, 4966975, 104975, 3254225, 3044275, 94372525, 2275, 70525, 65975, 2045225, 43225, 1339975, 1253525, 38859275, 38675, 1198925, 1121575, 34768825, 734825, 22779575, 21309925, 660607675]
  | 5, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 16 then [1, 7, 5, 35]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975]
  | 6, gap =>
    if gap ≤ 6 then [1]
    else if gap ≤ 16 then [1, 7]
    else if gap ≤ 18 then [1, 17, 7, 119]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639]
  | 7, gap =>
    if gap ≤ 16 then [1]
    else if gap ≤ 18 then [1, 17]
    else if gap ≤ 28 then [1, 19, 17, 323]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377]
  | 8, gap =>
    if gap ≤ 18 then [1]
    else if gap ≤ 28 then [1, 19]
    else if gap ≤ 30 then [1, 29, 19, 551]
    else [1, 31, 29, 899, 19, 589, 551, 17081]
  | 9, gap =>
    if gap ≤ 28 then [1]
    else if gap ≤ 30 then [1, 29]
    else [1, 31, 29, 899]
  | 10, gap =>
    if gap ≤ 30 then [1]
    else [1, 31]
  | 11, _ => [1]
  | _, _ => []

-- The concrete finite tables preceding this block are generated from the
-- upstream rank words and 35-point geometry. All uses below have a proved
-- fallback to the original arithmetic outside the verified finite domain.
private abbrev PrepFields := Nat × Nat × Nat × Nat × Nat
private abbrev PairRow := Nat × Option PrepFields

private def pivotOwners : List Nat := [2,3,23,11,13,5,7,17,19,29,31]
private def pivotOffsets : List Int := (List.range 71).map fun (n : Nat) => (n:Int)-35

private def fieldsOf (x : PreparedTest) : PrepFields :=
  ⟨x.factor,x.modulus,x.deltaInverse,x.period,x.table⟩

private def ofFields (x : PrepFields) : PreparedTest :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩

private theorem ofFields_fieldsOf (x : PreparedTest) : ofFields (fieldsOf x) = x := by
  cases x
  rfl

private def sourcePair (p q : Nat) (d : Int) : PairRow :=
  (q ^ d.natAbs.factorization q, (prepareTest 36 p q d).map fieldsOf)

private def cachedPair (p q : Nat) (d : Int) : PairRow :=
  let word := parameters q >>> (30 * (d + 35).toNat)
  let g := word % 1024
  let m := (word >>> 10) % 1024
  let inv := (word >>> 20) % 1024
  let (t,table) := rankTable p m
  (g, if t = 0 then none else some ⟨g,m,inv,t,table⟩)

private def cachedOwners : List Nat := [2,3,23,11,13]

private def pairRowOK (p : Nat) : Bool :=
  cachedOwners.all fun q => pivotOffsets.all fun d =>
    d == 0 || cachedPair p q d == sourcePair p q d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_2 : pairRowOK 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_3 : pairRowOK 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_23 : pairRowOK 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_11 : pairRowOK 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_13 : pairRowOK 13 = true := by decide +kernel

private theorem pairRow_pass (p : Nat) (hp : p ∈ cachedOwners) : pairRowOK p = true := by
  simp only [cachedOwners, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact pairRow_pass_2
  · exact pairRow_pass_3
  · exact pairRow_pass_23
  · exact pairRow_pass_11
  · exact pairRow_pass_13

private theorem pivotOffset_mem (d : Int) (ha : -35 ≤ d) (hb : d ≤ 35) :
    d ∈ pivotOffsets := by
  apply List.mem_map.mpr
  refine ⟨(d+35).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

private theorem cachedPair_correct {p q : Nat} {d : Int}
    (hp : p ∈ cachedOwners) (hq : q ∈ cachedOwners)
    (ha : -35 ≤ d) (hb : d ≤ 35) (hn : d ≠ 0) :
    cachedPair p q d = sourcePair p q d := by
  have h := List.all_eq_true.mp (pairRow_pass p hp) q hq
  have v := List.all_eq_true.mp h d (pivotOffset_mem d ha hb)
  simpa [hn] using v

private def safePair (p q : Nat) (d : Int) : PairRow :=
  if p ∈ cachedOwners ∧ q ∈ cachedOwners ∧ -35 ≤ d ∧ d ≤ 35 ∧ d ≠ 0
  then cachedPair p q d else sourcePair p q d

private theorem safePair_eq (p q : Nat) (d : Int) :
    safePair p q d = sourcePair p q d := by
  unfold safePair
  split
  · rename_i h
    exact cachedPair_correct h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · rfl

private theorem safeFactor_eq (p q : Nat) (d : Int) :
    (safePair p q d).1 = q ^ d.natAbs.factorization q :=
  congrArg Prod.fst (safePair_eq p q d)

private theorem safeTest_eq (p q : Nat) (d : Int) :
    (safePair p q d).2.map ofFields = prepareTest 36 p q d := by
  rw [safePair_eq]
  unfold sourcePair
  cases h : prepareTest 36 p q d with
  | none => rfl
  | some t => simp [ofFields_fieldsOf]

private def sourceChoices (remainder : List Nat) (gap : Nat) : List Nat :=
  divisorChoices (remainder.map fun q => (q,Nat.log q gap))

private def optionsOK : Bool :=
  (List.range 12).all fun len => (List.range 36).all fun gap =>
    decide (len < 3) || (options len gap == sourceChoices (pivotOwners.drop len) gap)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem options_pass : optionsOK = true := by decide +kernel

private def safeChoices (len gap : Nat) (remainder : List Nat) : List Nat :=
  if 3 ≤ len ∧ len < 12 ∧ gap < 36 ∧ remainder = pivotOwners.drop len
  then options len gap else sourceChoices remainder gap

private theorem safeChoices_eq (len gap : Nat) (remainder : List Nat) :
    safeChoices len gap remainder = sourceChoices remainder gap := by
  unfold safeChoices
  split
  · rename_i h
    obtain ⟨h0,h1,h2,rfl⟩ := h
    have h3 := List.all_eq_true.mp options_pass len (List.mem_range.mpr h1)
    have h4 := List.all_eq_true.mp h3 gap (List.mem_range.mpr h2)
    simpa [Nat.not_lt.mpr h0] using h4
  · rfl

private def quickKnown (N : Nat) (state : State) (pivot : Nat × Int) : Nat :=
  if N=36 then ((state.filter (fun a => a.1 != pivot.1)).map
    (fun (q,y) => (safePair pivot.1 q (pivot.2-y)).1)).prod
  else knownPart state pivot

private def quickTests (N : Nat) (state : State) (pivot : Nat × Int) : List PreparedTest :=
  if N=36 then (state.filter (fun a => a.1 != pivot.1)).filterMap
    (fun (q,y) => (safePair pivot.1 q (pivot.2-y)).2.map ofFields)
  else testsAt N state pivot

private def quickChoices (N : Nat) (state : State) (pivot : Int) (rem : List Nat) : List Nat :=
  if N=36 then safeChoices state.length (remainingGap 36 state pivot) rem
  else remainingChoices N state pivot rem

private theorem quickKnown_eq (N : Nat) (s : State) (p : Nat × Int) :
    quickKnown N s p = knownPart s p := by
  unfold quickKnown
  split
  · simp only [safeFactor_eq,knownPart]
  · rfl

private theorem quickTests_eq (N : Nat) (s : State) (p : Nat × Int) :
    quickTests N s p = testsAt N s p := by
  unfold quickTests
  split
  · rename_i h
    subst N
    simp only [safeTest_eq,testsAt]
  · rfl

private theorem quickChoices_eq (N : Nat) (s : State) (p : Int) (rem : List Nat) :
    quickChoices N s p rem = remainingChoices N s p rem := by
  unfold quickChoices
  split
  · rename_i h
    subst N
    rw [safeChoices_eq]
    rfl
  · rfl

private theorem originalPeriod {p : Nat} (hp : p ∈ Owner36OrbitWords.owners) :
    anchorPeriod p = Owner36OrbitWords.period47 p := by
  simp [Owner36OrbitWords.owners] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def cofactorWord (N : Nat) (s : State) (p : Nat × Int) (u : Nat) : Nat :=
  let value := quickKnown N s p*u
  match checkedRanks value [] (quickTests N s p) with
  | none => 0
  | some rs =>
    let c := value%47
    let bits := Owner36OrbitWords.intersectRanks p.1 c (Owner36OrbitWords.period47 p.1)
      rs (Owner36OrbitWords.word p.1 c 1 0)
    Owner36OrbitWords.rotate47 bits (p.2%47).toNat

private def wordCandidate (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) : Nat :=
  if p.1 ∈ Owner36OrbitWords.owners then
    Owner36OrbitWords.joinWords allowed (cofactorWord N s p) xs 0
  else candidateMask N s p xs allowed

private theorem wordCandidate_sound (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) :
    Sub (candidateMask N s p xs allowed) (wordCandidate N s p xs allowed) := by
  unfold wordCandidate
  split
  · rename_i known
    have owner := known
    have periodEq := originalPeriod owner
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
      simp only [cofactorWord,quickKnown_eq,quickTests_eq,hr]
      unfold residue
      dsimp only
      rw [Owner36OrbitWords.translated_index]
      exact Owner36OrbitWords.rotate_contains _ _ _ (by omega) (Nat.mod_lt _ (by decide)) full
  · exact sub_refl _

private def sparsePivot (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (p : Nat × Int) (allowed : Nat) : Nat :=
  if allowed = 0 then 0 else
    let us := quickChoices N s p.2 rem
    let reject := A325480Modular.Cert.rejectedChoices o v s.length us.length p.1
      (quickKnown N s p) (quickTests N s p) us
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
  simp only [quickChoices_eq,quickKnown_eq,quickTests_eq]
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

private def projected (N : Nat) (s : State) (rem : List Nat) (allowed code : Nat) :=
  sparsePivots Owner36FullChecks.packedOracle Owner36FullChecks.allAuthentic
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

private theorem empty_of_sub {a : Nat} (h : Sub a 0) : a=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases ht : a.testBit j with
  | false => simp
  | true => have := h j ht; simp at this

private def DoneUnder (N : Nat) (rem : List Nat) (s : State) (upper : Nat) : Prop :=
  ∀ actual, Sub actual upper → stateMask N s rem actual = 0 ∨
    siftMask N rem [(s,stateMask N s rem actual)] = []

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

private theorem span_append {N p : Nat} {rem : List Nat} {i lo mid hi : Nat}
    (a : span N p rem i lo mid) (b : span N p rem i mid hi) : span N p rem i lo hi := by
  intro j low high hv
  by_cases h : j<mid
  · exact a j low h hv
  · exact b j (by omega) high hv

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

def checkBlock (i lo hi code : Nat) : Bool :=
  checkSpan 36 23 [11,13,5,7,17,19,29,31] i lo hi code

def Covered (i lo hi : Nat) : Prop := span 36 23 [11,13,5,7,17,19,29,31] i lo hi

theorem block_of {i lo hi code : Nat} (h : checkBlock i lo hi code=true) : Covered i lo hi :=
  span_of h

theorem combineBlocks {i lo m hi : Nat} (left : Covered i lo m) (right : Covered i m hi) :
    Covered i lo hi := span_append left right

theorem seed_of {i : Nat} (h : Covered i 0 71) : checkOwnerSeed 36 i = true :=
  finishSeed (by decide) h

end A325480Modular.AnchorCertificate
