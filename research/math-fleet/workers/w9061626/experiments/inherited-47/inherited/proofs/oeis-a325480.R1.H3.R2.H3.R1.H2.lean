import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

-- Width-36 owner seeds 25 through 34. The modular arithmetic comes from
-- @parton69. The offset and child-coverage lemmas adapt @adammcarter's
-- accepted width-22 proof. Each token selects a subset of the current
-- pivots. Every branch carries an upper bound for its possible residues.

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

namespace A325480Modular

open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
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
  orbitFold_eq _ _ _ _ _ _ _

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

private def projected (N : Nat) (s : State) (rem : List Nat) (allowed code : Nat) :=
  partialMask N s rem (choosePivots s code) allowed

private theorem projected_sound (N : Nat) (s : State) (rem : List Nat)
    (code : Nat) {a upper : Nat} (h : Sub a upper) :
    Sub (stateMask N s rem a) (projected N s rem upper code) :=
  full_sub_selected N s rem _ (choose_mem s code) h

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

/-- Each five-bit token selects the pivots needed to bound this node. -/
private def checkUnder (N : Nat) : List Nat → State → Nat → Nat → Option Nat
  | [], s, upper, stream =>
    if projected N s [] upper (stream%32)=0 then some (stream/32) else none
  | p::rem, s, upper, stream =>
    let bound := projected N s (p::rem) upper (stream%32)
    if bound=0 then some (stream/32) else
      chkKids N p (fun child data => checkUnder N rem child bound data) s (offsets N) (stream/32)

private theorem checkUnder_sound (N : Nat) : ∀ (rem : List Nat) (s : State)
    (upper stream tail : Nat), checkUnder N rem s upper stream = some tail →
    DoneUnder N rem s upper
  | [], s, upper, stream, tail, h => by
    rw [checkUnder] at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s [] (stream%32) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · cases h
  | p::rem, s, upper, stream, tail, h => by
    rw [checkUnder] at h
    dsimp only at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s (p::rem) (stream%32) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · intro actual bound
      apply Or.inr
      apply expandUnder _ (projected_sound N s (p::rem) (stream%32) bound)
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

private theorem order36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_0_4 : span 36 23 [11,13,5,7,17,19,29,31] 25 0 4 :=
  span_of (c := 0x42318463084294a12148421085204842108421084210872208840428084284202808428084214210142084411284210842108421080a021404280a1084210842108424884110842028084280a1010a0210a10840508421082250842108421084050142101084210a10842108421084908840908421080a10108508420280a1084090842108125284210842108404280a108421080a1084210842108424892110240848421084202140428404214204840848421082a5842112422524225a46a10842081420280842108421084210a1084210421109210e9210842108421184210a12108521084294ac6118561c842108421084610842902421c84210a5294a461882) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_4_10 : span 36 23 [11,13,5,7,17,19,29,31] 25 4 10 :=
  span_of (c := 0x108c210842308421084210842908429084230842110c6308842108421084210108421084210a101421084210421186230e4210842118423184210a4290a421084291a42108421084410843b0842108c2108421084210a4210a421085210846318c230a410c842108c6118c210a528908421081090842108085010850842108409081210842101214842108c21484210842108842104210284050108421084210a5084050821088221842104421088610cc210a529481210842308521084210842208421c8422584614842b18520908420424210842101084210a108421024204242108414842108522484210842108c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_10_13 : span 36 23 [11,13,5,7,17,19,29,31] 25 10 13 :=
  span_of (c := 0x41084222104210842110404284210842028404284210842208411842108444208421084110821108421084050808508421084110821108420852108421084210a4210a42109042108411044210442081084210842142021210844108841084210852108542108421084210842108420280a108421084210842084210842304c22104210842108421084210842108421084210842108439882121084411042101421080850142110421084411041188210842108c3118c210a52b485210842148c21084210842308421d082108421088610cc210a5294852108423088841082210842108205080a021085080850842108421042108423084210842108221086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_13_17 : span 36 23 [11,13,5,7,17,19,29,31] 25 13 17 :=
  span_of (c := 0x2208441084220842108a2108421084210a42118421108421084210842108421040a10142108421042210442084210842108471084208c66188e108422110862188230842120882108422084210442108405084050142108411084110442108211046208861085294c441084210cc210842108420842108e4220ac41084210843308261085294a4490842118421084210842108421084210842108421084210842108421084210842188220c8c21084821084210842208421084050840501421084110844110421042108441084210842108521085210846108442108420884210842108421010a10842108421084208421084211861188211043) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_17_20 : span 36 23 [11,13,5,7,17,19,29,31] 25 17 20 :=
  span_of (c := 0x4210c4210c23108410841421084210842108210822108404210a02141108421084210842084410846104284202842108420842104421084042108504421084210842108210842108461104210842108c231842108c2108461982311851306841084420ac62088210847188c84110409084210242108221084202842028221084110842084210842108421084214a1291842108c234842108410842108421a0882110421088210842308421084210846108461084410842304c1088231043) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_20_23 : span 36 23 [11,13,5,7,17,19,29,31] 25 20 23 :=
  span_of (c := 0x74210842108421080421084210860184210842108418843108630882218c6118c630508085084050842108408421084210210842421088421082210821084210842108c6308c614a5611ae6308421184208423304c2384460d88631084208c2318c6918c6316c612108421084210842108084211088210210842421108421082108421084210842108c614ac29184618842104421042118461084211d8c431084210643144630c42098c8420214210808421404212108221084042142104421082208421084210842108423184294b084210842108410842108220882110840428221044210841084210842108421085230842118411084210841108211086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_23_26 : span 36 23 [11,13,5,7,17,19,29,31] 25 23 26 :=
  span_of (c := 0x621cc431884318410a1084210822102421084210806100c21084210842088208422084411886308c60a101085084210842108420421024204210848421084411042110422084210842118c730c4614ac6b184842108421084210842042108821084204210848441104210842108421084210842318c2108460882109457184c110474b10c622102420484210842100c201084210c2100c20484210842102420484090842108420184021084218420184090842108210443188411886208c63190842108421084210842102108421084084212108422108410884108421084210842318c231852b1842318c2108411042108426088210843) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 25 26 27 :=
  span_of (c := 0x318c220882318c6210463188631842084210a021084210850842102110421084084842108421084210884210842108421084358c24210842108421084210842102104421084204842108421084210844108421084210842208c23190842108421084210842108108121084210810908421084210842208421084210842110d6348c2108c23084110842108421104210842108421084210842110421084210842110c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 25 27 28 :=
  span_of (c := 0xc620844218843188631886118c108421084210850842108420481084084210908421084210842110421084210842308410842108421084210a10842048108421081090842108421084211084210842108421084b2108405080a1084210842028084421084210242108421084210844108421084210842208c630a46321084210842108421084210240842108421021210842108421088210842108421084411ac61184211a439084210842108c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 25 28 29 :=
  span_of (c := 0x43104211246218c43488530821084210842842108421084084210210842421084210842108421084210842118c6108c80a1010842840508405080842210842108409084210842108422084210842108421104214c46148c2c2108421084204812108421021084210842042421084610842208421084210842110421590842108421084204210842108421084210842108421084220842108421084211042308c2108223084210842108422104210842108421084210840908421084210844108c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_29_31 : span 36 23 [11,13,5,7,17,19,29,31] 25 29 31 :=
  span_of (c := 0x42942609486298c2304c428446318c6b0441198c609826088421084210842108421084210842102109084211082210841104421084090843084211a4210826208842104410884210808508085084210842088411084210863184708821a18c211884318c6318c63044631842084210a02108421085084210210842108408484210842108422088421084210842108430ac130ac6421084210842108421084210210842108421024210842108842088221084110842104411908421084210842108108481084210842108421084210844210842108421084210842106608422108c234842108421084221082110842101084210a0210a10840508211084210c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_31_33 : span 36 23 [11,13,5,7,17,19,29,31] 25 31 33 :=
  span_of (c := 0x8481084c62102109021084a230471108421084210842108421084210842108109084210842210842108421084210842108425866158c6188c2318c21084610842318c6308c290c61214422148431826318a6208863044108421084210842108848108421084210842108421084211084210842108421084210873084240842108421084212042108421084204842108421108421084210842108421084210c6148c6308421084210842108421084210842108420424210842210842108421084210842108420ac611842118439084210842108e21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 25 33 34 :=
  span_of (c := 0x29042108421084210840908421084210842108421084220841084a10908610842108421084210842108421084210842108421084210842108421084408426084421084210842108421084210842108421081090842108422108421084210842108421084358c6148c6308421084210842108421084210842108420424210842108842108421024204242108421ac691842118469084210842108c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_34_37 : span 36 23 [11,13,5,7,17,19,29,31] 25 34 37 :=
  span_of (c := 0x94221084210842108421084210842108421084210842108e6084a428422108421084210842108421084210842108421084210842108421084211843084c2318c630c42b18c6b08c2318c2108431084230856108c290ea4288421842109085114a4084a1108d6118521084210842108421084210842108421084204842108410848421084210842108421084218c610842108421084210842108421084210840848421084421084210842108421084210841584210842108421084210842108421084084212108442108421084210842108421084308c2108c23084210842108442108421084210108421084210a10842108421084210c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_37_39 : span 36 23 [11,13,5,7,17,19,29,31] 25 37 39 :=
  span_of (c := 0x620421198c50902408c26208421084210842108421084240842042108484210842108842108421084210842189611c6294ac2198c210842108421084210842408421084084210908421088421084210842108421084358c23084234872108421084210c71094210842108c2620421090c6308c6108421084210842108421084108842102109084210842210842108421084210842108614a92318c21084210842108421084210842108420421090842108422108421084210842108421ac7118421084210842110842108220814210842101420844210842108421084210861184210842108423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_39_42 : span 36 23 [11,13,5,7,17,19,29,31] 25 39 42 :=
  span_of (c := 0x90a20902509481312c6310463084624a96308c630842108421084212108421021084084210843021084221084210842108420426b184610846118421084210872218c408421098c52088121046318c6088c6318421084210842108421090840842108108421210842108212108421084210842104611846118421088421084210842108421084210842108421084210842108421086108421186610e2609825314c128441118c6208c631a5291856318c2308c630842110842108421084210842108421084210842108421084210842108610842318c61087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_42_45 : span 36 23 [11,13,5,7,17,19,29,31] 25 42 45 :=
  span_of (c := 0x129021084c209242108421084210842108108421084210c084210848420482108421044908c6118c210842108421042842108421080421086108421084210841084210842108425284a18c211882308c61084211842108c389822288222908431044308c42084210842108421082108508421084041086108421014210142104220842108425294910462125621084108c23084210843290212182121822108421084210842108421084210842108421084210842108441108208844210c621084a12c6218c61184611842108c2108423186) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_45_48 : span 36 23 [11,13,5,7,17,19,29,31] 25 45 48 :=
  span_of (c := 0x10c1198830908630842218c225282210943184231042118c4108423084388497094240884210842108421084084212042108421210842121084210421084210421084210842421081210804210842108610840908421082108421084118c421044a1286210462188221084308421104210c24888421084210842108421084210842108121084210842104c30888530842108421084212048421080421084210c210842108421082108421086118c6118c4a5294a5882110423088420842118421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_48_50 : span 36 23 [11,13,5,7,17,19,29,31] 25 48 50 :=
  span_of (c := 0x6184210904630884118c22129425294a08842184610842421081210840908421080421840308421084210821084210c4210841084230c24a484210842108421084210842108421084210842108422d8212184421242108421084142108409080421084300843084204842108410842108408842108411210142048420108421084308421084210842104211044149421242108420842108508421010421084210c20214210842108210842108425284a0884258421084812108421084030806100861084030812108421042108421284248c841084210842108422080a0210a1084210842108421084308422086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_50_54 : span 36 23 [11,13,5,7,17,19,29,31] 25 50 54 :=
  span_of (c := 0x84a6210c4308424210840908402108421084210842184210842108420883184691284a1094a1084250c2310c41184631083a0c42108421021084210842108421084210908421210830882210c63189210821421080a0280a0108421084211042284210142108421083129421294a1284a08c230882421084210842108421080421084308421084210842108420f6210822106431042318c6312c695094a5290a4294a52c611886358c211042308212884420886318c231094a529411084a08c23088210908421024210806108420120430806108421084210421084310c2310422087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_54_58 : span 36 23 [11,13,5,7,17,19,29,31] 25 54 58 :=
  span_of (c := 0x121842310c6210849129425084a5094a488411046310c2310c2108461108424884a02b424894a5294308c6321084210842100c20108421084210c21084210842048350c21d0c4158c2210842524425254a1292a50843088242108421084201084210842108421084308421084210811882308c61948212108420108430084210842108421086108421084104220882308c49129411294a5294a5266118c6358921106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_58_60 : span 36 23 [11,13,5,7,17,19,29,31] 25 58 60 :=
  span_of (c := 0x8842040c02108421084210842108421086102121082204842100842108421084210842108421842108420c6210842529224894252849108425096110c6308784090804210842108421084210842108601840902204d41c5084210804210842108421084210842184210842102a0508421084021084210842108421084218421084210615847910541485288421084210842104210842108421108421084214205288428084210842088210842108421108428084214205294856421084210840210842108421084210842184210842042961024210804210c0210842108421084210861084210210a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_60_71 : span 36 23 [11,13,5,7,17,19,29,31] 25 60 71 :=
  span_of (c := 0x18c221884a5294a10210842108421042108421084210844210842108444a0284a5084a1284a18823086) (by decide +kernel)

private theorem seed25 : checkOwnerSeed 36 25 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span25_0_4 span25_4_10) (span_append span25_10_13 (span_append span25_13_17 span25_17_20))) (span_append (span_append span25_20_23 (span_append span25_23_26 span25_26_27)) (span_append span25_27_28 (span_append span25_28_29 span25_29_31)))) (span_append (span_append (span_append span25_31_33 (span_append span25_33_34 span25_34_37)) (span_append span25_37_39 (span_append span25_39_42 span25_42_45))) (span_append (span_append span25_45_48 (span_append span25_48_50 span25_50_54)) (span_append span25_54_58 (span_append span25_58_60 span25_60_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_0_3 : span 36 23 [11,13,5,7,17,19,29,31] 26 0 3 :=
  span_of (c := 0xa423184610a421085210a5210c529084210846308421c843308521484210a4214a4214a1210842108c69108421080a02842021420210a0280a101421084110421c8c6118429084214842948449508109081210842108084280a10142108109081202421084210a922108420280a1080a028084210a028405084210421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_3_4 : span 36 23 [11,13,5,7,17,19,29,31] 26 3 4 :=
  span_of (c := 0x2210840428084284202808428084284210142084411284210408501404214202108421404280a10821084424842208821108421080a0210a101084284050809108421084a108421084210842108421010850142108421084210869084221084210842108405080a0280a028421084210842102690894a1084210842108404210850142108421084210842108490844910842108421084210108501405010a1084210842108435284210842108421010a10108501405084210842108409292210842108421084050840508405084210842108421026908d42088421010a02108421084210a0280a021421084108921087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_4_9 : span 36 23 [11,13,5,7,17,19,29,31] 26 4 9 :=
  span_of (c := 0x10842310842108421084210842108421084210842108421084210c2908c610a42908421484294844950842108421084210842108405014210842108421084210821064210842318411086210842308461484294a4690252b084214a4614846118c21084190842308433084314a4290a529484224a4614846118c2108419084610882210842108421080a101404280a108421084210842108221084210842108420280a0280a10840508421084210842084230c521485284a4210a5214a4230846108421c846108c610852b081214a529084694851908c2118421083) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_9_11 : span 36 23 [11,13,5,7,17,19,29,31] 26 9 11 :=
  span_of (c := 0x21042108c608843308212102421084210422028421014202142028421084208441084230824210842104408484210840421085084210842088109084108421084210a4214c4209088210841104421080a10808421421080a108221084210421084242084110842108410884050842101404284050842108111042108521084211a2218843908421084421084210842108421084210842108421084210842108421082110c210a5290a4294ac2108c2918842108420882110842108404280850842108421042210841084610a4215a421083) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_11_13 : span 36 23 [11,13,5,7,17,19,29,31] 26 11 13 :=
  span_of (c := 0x410842108421210421104108841088420280a0280842842088220882108842088290862908c29485214a5420504204842108420424202842108420484090842108408842108429084422104208822108420844202840428420214210842108410842108429887210a4219084108421084211042108421084210842108421084210e42084621084210842308461884294a429025630842310842108421084210842108421080a108421084210842108210842108c21184230c421047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_13_16 : span 36 23 [11,13,5,7,17,19,29,31] 26 13 16 :=
  span_of (c := 0x1088410842108421108421084210842108421084210842108421084210842108421082110921182210a529108421084210842108408484210842108109084210840908210842108421485131842118433084110821104221c8821148210846318423184290a421085210a4211284210842108421084210842108421084210842108421082108421084690842108433042108ec211882108461984218a4610a42108521108421084210842108421084210842108421084210842108210842108529088421084210842108421084210840508421084210842108410842108463084210842318410883) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_16_19 : span 36 23 [11,13,5,7,17,19,29,31] 26 16 19 :=
  span_of (c := 0x861084630886108423210421084205042088421084042840508421084110822108421082108421984230c4290a42108c2118422208421088210841104421080a1080a02842104421042108421084210846310842108421084210842108421084210842108421042108421084210852108421042108c211d042110c220842108c3308461086210842118421d8463108442084110842108410884050842108404282210821084210842108521084210422108421084210842108421084210842108441084210846084210c84221042208421184410866108529485215086108c61042210442314220847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_19_22 : span 36 23 [11,13,5,7,17,19,29,31] 26 19 22 :=
  span_of (c := 0x842188421086118843084311a423184214a6242108421084210842084210441108420280a08442108121042108421084210842118463184211104210841108420882210841108405014210822084210842108421084231843b042108421104220d08431084310c631042118c1084280a10842108410842108421010842842108421084208842084210842114c63184114a52108c209842098221082108821084220c88210844208441084230824210842108421084210842108421084210842108421084210841088210846108861085294852318c210896110c21104210842108421084210842108421084210842108421084211442318411047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_22_24 : span 36 23 [11,13,5,7,17,19,29,31] 26 22 24 :=
  span_of (c := 0x422188631884210c490882118d142108405084210842108108422084084210908422108420884108441084210882358c8421084210842108421080844211042102109084221084208421084210842108421086211ac2318c3108c6108c108421084212962110472310c4218c2318c631042118c840421420284210842102108421081084210908142108421084208441084210846958c311ac2958c6908c2108230882210842084410847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_24_25 : span 36 23 [11,13,5,7,17,19,29,31] 26 24 25 :=
  span_of (c := 0xc4114861210842108221080610840210842180610842108421042208421844b18c61084231a21420214210142101421081084210840842121084221084108841084210842108423190842108421084210842108088422084210212108422108410842108421084210842108e6148d6318d630844210842108421084210842108421084210842108410842108421084210842108c6108230884210821304211087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_25_27 : span 36 23 [11,13,5,7,17,19,29,31] 26 25 27 :=
  span_of (c := 0x30908421080421084210842108421084210c21084208211108420481210840210842108421084218060184090842106310c6088a41584220841314c63084842108421084210842108420421044210842108421088220842108441084210842108423210842108421084210842108108441084210812108422088210842110421084210842108623210842108421084210842102108821084210212108441104210842208421084210842108c6108c1108228884210842084411087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 26 27 28 :=
  span_of (c := 0x6218c61188422108421084210840908402108421084210c2108421081204210846118c6118c6318c6104210842108421084284210840902108420424210842108421084421084210842108421242319084090842108121084204842048108421084210842108421084211042108421084210882308c6321084210842108421084210210842108421021210842108421088210842108421084411b084210842108421084210240842108421021090842108421088210842108421084410cc842108421084204210844108421084210812108421084211042108421084210882318c2108c3118c211842318421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 26 28 29 :=
  span_of (c := 0xc6290c4208c42082142108421084210242108042108421086108421081204210842208c6308c4310c6308a2118c612108421084210842108421084204210842108421084210842108441084210842108422084631908421084210842108421084084210842108109084210842108821084210842108441085842108421084210810842108421084210842108421084210882108421084210844108c130462108261182210e42084421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_29_31 : span 36 23 [11,13,5,7,17,19,29,31] 26 29 31 :=
  span_of (c := 0xc6099084210842018042108421084210842108601842048108c431086308c1208c4310c4b0822118d6318c142108421084210242042408421084210842108421084221084210842108421084210813546108c421042231842308460884210ec6218c4310843108624864210c4308b2118561186642108421084210842042120421084210842108421084221084210840908109084210843c4c2108421084210842108421084210842102421084221084210842108421084210813182210863104c210442098421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 26 31 32 :=
  span_of (c := 0x120482218a621021098d43088210421318c61084240842108421084212042108421084210842108422108421084110842108421084210c6308421204210842108421090210842108421084210842110242108421084210842108421086308c290842108421084210842108442108421084210842108421084210842108421084218621184210844108842088221080a1080a0284210822108220884210812108410842110422108421084210842108421084210842108421084210842105210842108c71108421080a02842021421010842842101421084108821087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 26 32 33 :=
  span_of (c := 0x304421084210810842108421084210842108484210842314c2210840882108502108421084210902108108421084242108421084210842108422144621a2409826108421204210842108421090210842108421084210842108842108421084210842108421084318431084810842108421084240842108421084210842108420848421084210842108421084210c6308421084210842108421084210842108420424210844210842108421084210842108408ad6318c2108c31084410884210842108421084210842108421084210842108421084098c21108421084110841108405010a02840508420882210841108421842198421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 26 33 34 :=
  span_of (c := 0x10c1084c1304c4308210902208846318c6188c6318c2908421084210842408421084210842108108484211084210842108421084210842108630846308421084410884210842108421084210842108421084210842108421084210c61484210842318429087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 26 34 36 :=
  span_of (c := 0x8520421088c12908608421210263084210842108421084210842108421084204242108421088421080a08842104421084110c2318c21084210842108421084210842108421084210842108422108421084210842108421084210c71084210842108421084210842108421084210842108422048421084210842108421084210c310842108421084210842108421084210840908421084221024210810848109081210843586210842108421084210842110842108420284210842108421084210842108421081318c2108c6118c211842152421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_36_37 : span 36 23 [11,13,5,7,17,19,29,31] 26 36 37 :=
  span_of (c := 0xc81088c1190212942631422104463084210842108421084210842108421084084842108441108421084210842108421084212c63082631862108421084210842108421084210842102109084411084210842108421084210842104210842108421084210842108421084204210908422108421084210842108421084218c2104c21084211084110842088421080a1080a0284210822108220484210812108614844210842108421084210842108421084210842108421084210842184210842118e21487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_37_39 : span 36 23 [11,13,5,7,17,19,29,31] 26 37 39 :=
  span_of (c := 0x131286294a108421290443142630c42108421084208842108421204211040842421088210884210842108421084210842124214a22318c61084210842108421084212042108420421084844108422108421084210842108421ac6304c2108c2118c210c42198438982110442108421084210842108421084210842108421084210842214263048409c25104423182530a4210842108421084210842108421084210810908420842108424204842108421021210263084210842108421084210842108421084204242108421042421084210812102121084208c114cc2118c211c222104221104210842021420284210842021420884210842042420442108421084610a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_39_42 : span 36 23 [11,13,5,7,17,19,29,31] 26 39 42 :=
  span_of (c := 0x40942209825090a1298d430842304c6152c2318c1308c6108c6108c621088610842108421010a10142108421010a104421084210261084210843b0421114c508c240902621882118c631896118c631856308463084631084210842108421084210842108421084210842108421084208421084210874084c628422108421084810842108421084210842108421084210842108442188109046290c63082211ac6918c33084210842108421084212102108420421084242108421108121084210842108420ac3318c21082211084220842088221084050840501421084050842104421084098c2118423043) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_42_45 : span 36 23 [11,13,5,7,17,19,29,31] 26 42 45 :=
  span_of (c := 0x109283910830844125842318c631094250c6110c620ac630842109084210842108420108421084210c210841088210842108421842118423108421084210842108421084210842108421084210841086109082310a628484258d63084431894a52c2318c4218c610886108c63084210871094a3884441082121844108421084210842108484210842010861084210842108420842108421084210421084210842108421204842100c0210921084204842108210842108421084210c21104425084310c6310442184211842310842108421084210842108421084210842108421084210422087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_45_49 : span 36 23 [11,13,5,7,17,19,29,31] 26 45 49 :=
  span_of (c := 0x4211088130442308863184425284a529430884210c2a10843084230884420844108421084042140508421084420844104291021118263048611856108422529625094104c2318c6308422084411843a8421090a408826110861084210842108484210842108042108610842108421084208421084211021104221294b10c4210c63188421042108c621108211042108421010a1014210842110821104210c210a2109445214a131247318c41084225894b1842108421084210848421084210840210843084210842108410842108421086318c411842108c2110442108421084210842108421084210842108421084210c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_49_50 : span 36 23 [11,13,5,7,17,19,29,31] 26 49 50 :=
  span_of (c := 0x425042108421084210842108421084210842108421084210845a84a4108421084242102420108421084210843084210842102420884124421242108421082842102420108421084210c2048409082208842084410d4110942125410842108420a108420284041084210843080a021084210a08421084248421084212021421080850084210842110a108405084202421084212922109420842108424210842108420108421084210c2042421084208421084208421210842108421084210840210c210842108421084108421084a1284121042208421080a20842028085010a20842208421044210462107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_50_54 : span 36 23 [11,13,5,7,17,19,29,31] 26 50 54 :=
  span_of (c := 0x9424150c43104625044a188495081a128630886118c6218c620c61098c411086112a49128521092a1084a0842109084210842108043008421084210861084210840504420861109630908421084204806108420108421086108421084090441108310c4218841c88421884118823189231084312941084208421404210842108421042110842108428085084048421094252c6118c6208484084842108421084021084210c210840248421084108821ac23188210871098c210902108421084210842108421024210842108421084611484118c210842109084090840300842108421084308421024210841084210c6118c4a5094a5094250c43188615884218421106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_54_58 : span 36 23 [11,13,5,7,17,19,29,31] 26 54 58 :=
  span_of (c := 0x10c4310c2118c4212822128424280a5244b188231092b107431882218c621894a4a80a5294a5221084210842108421082108421084421084210842142104a52c2110c2218c631071318c6110c4308c4a489415294a50942128611886261084210842018061008421084210861084210840904418821187121482218421090842048420108421084210842108610842048421082188430894a509221294a52c425046318c6318c21185) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_58_71 : span 36 23 [11,13,5,7,17,19,29,31] 26 58 71 :=
  span_of (c := 0x1188611894910842501405294a1094a50843108620e56908c631094a108495294a5084a5094a0886210c61c882118c6212c491292a5094a089421084a08c6218c615888121084201084210842108421084210861084210841e82109080601084210842108421084210c2048409021084290a2410428421084201084210842108421084218421084210834421121084041084210842108421084218061084210814e4425a9114a4108421084210842104210842108422108421084210a07220a884204842100860108421084210842108430842108420d24210812100c201084210842108421084218409024210315ae24210842010c2010842108421084300861084204815a7) (by decide +kernel)

private theorem seed26 : checkOwnerSeed 36 26 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span26_0_3 (span_append span26_3_4 span26_4_9)) (span_append span26_9_11 (span_append span26_11_13 span26_13_16))) (span_append (span_append span26_16_19 (span_append span26_19_22 span26_22_24)) (span_append (span_append span26_24_25 span26_25_27) (span_append span26_27_28 span26_28_29)))) (span_append (span_append (span_append span26_29_31 (span_append span26_31_32 span26_32_33)) (span_append (span_append span26_33_34 span26_34_36) (span_append span26_36_37 span26_37_39))) (span_append (span_append span26_39_42 (span_append span26_42_45 span26_45_49)) (span_append (span_append span26_49_50 span26_50_54) (span_append span26_54_58 span26_58_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_0_4 : span 36 23 [11,13,5,7,17,19,29,31] 27 0 4 :=
  span_of (c := 0x1a421084210842108421084214a4210842908c230882210840501421014210108421421080a108420884108439084210842108421084210854090842048121010842108421085081210842048420a421084290852348421064210842108421084210842948421086210a45908520884210842108421084204a521084214842912422108421084210808508084210a021421084210841483) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_4_5 : span 36 23 [11,13,5,7,17,19,29,31] 27 4 5 :=
  span_of (c := 0x44210442108421014202142108421080a1012210842c8d210844210842108421080a021421084042842108421084210849129489024210812108121010a101405081204842108121041048410908408484090842021085010850842108408481210848889224842110842108421084210842028420284050842108421084212411108421084210842108421010a1080a10842108421084218822104421084210108421084280a1080a101221084210942104421080a02840421085010a02842101421084108859108421084210842108404280a1084210842108421086908841108404214042140428084210a0214202841107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_5_11 : span 36 23 [11,13,5,7,17,19,29,31] 27 5 11 :=
  span_of (c := 0x210842108c230842118429084210842108c210844108c21d842088341484211104110841108420280a1080a108420280a1084110842088310842108421084210842108c3908421184611c421c841908421184610842148c2108421084211842108c6118463084310c42108c23084210a4290842108421085210846148422904230862108c23084211842908421084210852108463084631042108721184411044210142101405080a024405080a0884210842108610842148c21084210842104842108421084210808421420214210842108421084210921084298844104423086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_11_13 : span 36 23 [11,13,5,7,17,19,29,31] 27 11 13 :=
  span_of (c := 0x6108421084221084410442104421080a02842028421080a0884208842108220a4442084410842108211080a1080a108085082210842108210842108521084690642108421084221084210842108421084210842028421084210442108421042108421c8422108421084208842104421014050842101421082210842084210843a10842108421084210842108421084210842108421084108421084211044208821108411014042108508405014210421104210842108842084210842108441084210842108422084210842108429c841086c23184210884220822108221084050142101421084050442104421084110c2108421084210842108421125210846108c21c8471086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_13_17 : span 36 23 [11,13,5,7,17,19,29,31] 27 13 17 :=
  span_of (c := 0x41104410842108422110421084411042104421080a02842028421082110842088421042118442108442084410842108211080a10842108211084210842084210842108c21084610a4210842108421084230442088a110421090821184420842118421084210842108421084235842108c21044510421086c21184430842110842108421084210842108421084210842108421084210842108230842108421084210842108463084211842308221044118882108421084611842108823084210842108461084421084210842108211080a10808508085080a10842104210842108c6108c2098411887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_17_21 : span 36 23 [11,13,5,7,17,19,29,31] 27 17 21 :=
  span_of (c := 0x8c2308841184211042108c2308421184610842108421184210822908a10904208432118422088611842108442108421088410882108421010a10142108421044208822108420842108441084210842108421084211ad210842188461184214841a184420882912821084610842108421084210842118c210842088421084210842110421084210842108421084210842108421086208841084742108230842208421104410842248c21084210842348421182111842108421084210842108421084210842108421084210842314420842) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_21_23 : span 36 23 [11,13,5,7,17,19,29,31] 27 21 23 :=
  span_of (c := 0x108882208842108421080421084210843080610842108210863108421844110c6108c23182842021405080842142021210842108421084210842108410842108421084210842318461584210842108461084208c21088c6104a10d884110c6248c6210c2118c6188421210842108421080a108084212108421080a10842108421082108421084210842108c21084311842108c42108421084210842104421082202842028421042108421084210842108461084210442088221084210842108421084210842108421084210842108470847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_23_25 : span 36 23 [11,13,5,7,17,19,29,31] 27 23 25 :=
  span_of (c := 0x18863104621025118c43184240501421084210842108420421204084210908421108421044210422084210846094c21084610842318461084108842108621182108442108421084210842108421084210842108421084218843b0a86218c12108430886208264202142101421084210840842110408421084842210842108421042108421084232108405014050142108420421088210210842421108421082108421084210842108c210846108423084610848210842108421082210842108421084210842108210842108421084210842304421044108821084211087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_25_28 : span 36 23 [11,13,5,7,17,19,29,31] 27 25 28 :=
  span_of (c := 0x32108420108421084210842108421084210c2102120a631ac6110c621084308c6108963842108421084210842842108408441084204242108422088210842108421084210842118421082210892308c2108611084210c42308221084210842108421084210842108821084210842108831087531908421084210084210842108421084210861084210841886210c64090842108421084090804210842108421842108121082104221086110c23188230ab61084218842108c230842084421084610822088411087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 27 28 29 :=
  span_of (c := 0x4914841908631086298862088430848084210842108421420280a108408421081090842108421084211084210842108421085318280850840428420214042842021108421084210842108421084211042108421084210882118c611cc6121081210242108421084090410842108421021210842108421104210842108421088210c431084210442108c61082208c421887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_29_30 : span 36 23 [11,13,5,7,17,19,29,31] 27 29 30 :=
  span_of (c := 0x208c2218c42188430421421084210842108421080421084210c2108421084084210844108810842840508121084210840300842180430840908421021084211042110c6310c5308410842108421084280a10842108408421081090842108421084211044210822108420886318c642108421084210842108421084084210842108421084210884210842108421084210842108611866104431084211842108c6108c2318423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_30_31 : span 36 23 [11,13,5,7,17,19,29,31] 27 30 31 :=
  span_of (c := 0x82308c621886218c73182108421084214210842108421080421086108421024084210842108421084621886108e8421084210842108421084210810842108409084210842108422084210842108421104410cc6421084210842108421084210840842108421084210842108842108421084210842108421086118c608e461084210442108c610822098423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 27 31 32 :=
  span_of (c := 0x6210441588842108409024210840210842108421084308121021084210844318860842842108421084204842100842108421842108108421084210842118c63104631a420842108421084210850842108408421084084842108421084220844210842108211082321084210142028421084210812042108421024210842108442108421084210842108421046318c6198c21084210842108421084210842108421084084842110842108421084210842108421084148c2108423084211ac210c442108221080a02840421084210a0284210142108220884318421887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 27 32 33 :=
  span_of (c := 0x4090a510842408421084084210842108421084212108421084211824112811084810842108421084804210842108424210842108421084210881088a6090421042108421084210884210902108421084210842108421084220844210842108421086084c2108c2108421084210842108421084210842108421084090842110842108421084210842108421084308c2308420984210846108c2388431087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 27 33 34 :=
  span_of (c := 0x108521021318c6210842048421cc211cc21090210842108421084810842108421084210842108442108221084110442108411084218c6918d2b0842108421084210842108421084210842102121084421084210842108421084210842105210842108421084210842108421108411084110442108421084210842108421084210421084238842118c211a442108421084210840421084210a108421084210842104431c423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_34_37 : span 36 23 [11,13,5,7,17,19,29,31] 27 34 37 :=
  span_of (c := 0x144128cc1084842902508a21098c210842108421084210842108421084210840848421084220844208842108421084210842146631444b18a2108421084210842108421084210842108108484221084210842108421084210842108210c42108461084238c42308c6108c3984a135821094a50902418421208c135842108421084210842108424084210842108421084210842110842108421084210842108421084308421084210842108421084210842108421084210242108442108421084210842108421084210c230862108c69084211842308c21108421084210842108405084042842108421084210869087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_37_39 : span 36 23 [11,13,5,7,17,19,29,31] 27 37 39 :=
  span_of (c := 0x21094e6208421084210842108421084210842108421084210842108423042608424218853104631842108d210846118461084630842108c21084290871314c6318c108426310c329422118c690842308421084210842108421084210842108421084084242110442108421084210842108421084308c2308421488210884210842104411084210840508085084210841108109084210861084211842308d2108842101404284042108421085084202842108221a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_39_41 : span 36 23 [11,13,5,7,17,19,29,31] 27 39 41 :=
  span_of (c := 0x1214863042508424210c6308863084210842108421084210842121021084084242108421088421084210842108421084218c631846318c230842108423084211842118461842489421084210908428422210c2318c6108421084210842108421084840842108109084208842210842108421084210842108290842108421084210842108484084210810908420842108484210842108421084210829184210842108421084210842121021084204212108821082121084210842108421084218c610446108421084421084110842104421080a1080a02842108221082208842108121842108c2108c23187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_41_45 : span 36 23 [11,13,5,7,17,19,29,31] 27 41 45 :=
  span_of (c := 0x210842210842108421084210842108421084210842108421084218421090c2088c22084231884a1242308421184610842118c210842108749148218421214c4210c23088420894252c6210c6310c431042108c2108421084308c2108422108421084210842108421084210842108421084210842108a120425084c611844318941108430884218461184211082108423084210c86090210886320cc131882108421084210842108424204842010861084084842108410844104421088218823984210842108421084210848420421081084242110421088421084210842108421084b084211842108c2308c2108c610842118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_45_50 : span 36 23 [11,13,5,7,17,19,29,31] 27 45 50 :=
  span_of (c := 0x119a26094a1218c4210423089421094248422084411844210421188210c210848109884310c620c4631084a1284a50462104230884208422184210c262148210842108421084210842108421084204842108421084218822304863084431842252c625044308422184611842118c2108438842108a86204261144411044118841084210842108424210842108420108430842108421084208421084210842109410444208c2210c2108861084210cc108421084250908431842218c411294a1882318c420842108421204842042421080421084210c2102420842108421084210861084210842908423086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_50_53 : span 36 23 [11,13,5,7,17,19,29,31] 27 50 53 :=
  span_of (c := 0x4104a609884318c531824a1294a528621286118863082430842210661128631086310c6310541108625096252c6118c210842109084210842108042108421084308421084210841084210c621a441084211861084a40884210842108420421084210842108424210842108484210429294a16c2108421084842108421080421084218061084210842108410842108410842108420850242100c02108421084210c21084088842084210842d284a5294a12842509624842108421090842108421008421084210c21081210842104210842108691882108422107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_53_58 : span 36 23 [11,13,5,7,17,19,29,31] 27 53 58 :=
  span_of (c := 0x24318c4308c631084a0a1491090a02949104621042308c411882121080421084210842108421084210861084084841044110c6310c1085084210142100842108421084210861080a108421084109411094a524424894b1844318c4348841d0c431242109084210804210842108421084210861084210812106308c4318d4a4a9415294a50942484610842208c2308662104431886310c5312542529485296252c6118c6310c230842184821084210842108421084210840908421084210842110a6310c4218c210842421084210840210842108421086108421084210841088218d4a50942529425084208c431046108421107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 27 58 59 :=
  span_of (c := 0x21084201084210842108421084210842184210221a8412108420424021084210842108421084218049021084840902421084210084210842108421084218421084210842042c2108421084021084210842108421084300c21084090818a54085014210842010842108421084210842284210842028144210a1084210084210842108421084211421084210141a5108421084210842108210842108422108421084210a0249504688422084210842108410842108421108411084210842114421084210842108420842108421088421084210842108a422d8e2b2108121084210084210842108421084210861084210240a48421084210840210842108421084210843084210842106b21084204840300c0210842108421084210c21024210841908120484030084300842108421084210861024210240a8812042403080421084210842108421840300909021487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_59_71 : span 36 23 [11,13,5,7,17,19,29,31] 27 59 71 :=
  span_of (c := 0x2188631094a189421090a528421094a12c6250c620ec4b18d4421084201084210842108421084210843084210841894a5294a109425284a50210842808421082208421084210842210842808424a5292110821084630d08421084021084210842108430084300c21084210830b08421084021084210842108421084218421084210821884252c4a1294a52942529425044208442186611086110c42108425294a52942129442101421084021084210842108421084301421084090421882318c41187) (by decide +kernel)

private theorem seed27 : checkOwnerSeed 36 27 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span27_0_4 (span_append span27_4_5 span27_5_11)) (span_append span27_11_13 (span_append span27_13_17 span27_17_21))) (span_append (span_append span27_21_23 (span_append span27_23_25 span27_25_28)) (span_append span27_28_29 (span_append span27_29_30 span27_30_31)))) (span_append (span_append (span_append span27_31_32 (span_append span27_32_33 span27_33_34)) (span_append span27_34_37 (span_append span27_37_39 span27_39_41))) (span_append (span_append span27_41_45 (span_append span27_45_50 span27_50_53)) (span_append span27_53_58 (span_append span27_58_59 span27_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_0_5 : span 36 23 [11,13,5,7,17,19,29,31] 28 0 5 :=
  span_of (c := 0x3084211842108c20884210a529484210a42108463044421044210140428084210850108428421080a10843183210846108421485210840b0a92108429084211886118c19084610842148c210842b02521084290842110c42108421084210140428405014050842108421084208c6184423084210a429084214a529084214842108c6158430c84230822108421084210e421084290a4230842210842108421080a101084210a021421084210841483) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_5_6 : span 36 23 [11,13,5,7,17,19,29,31] 28 5 6 :=
  span_of (c := 0x2108840421405014050808421405080a02842084211244210842108421080842108428084884210842108421092108442108421084210840421420280a028421084210842108428884210842108421084050840508085084210842108421084a489210824090842048420481042140508420481210842048420484912449084210844110822108421080a1010850140428405080a1084204822d292208421084204210842108421084280842109084211042248842084420284210108421404210a108421012208842184421044210140508421010a1010a028421080a10843487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_6_12 : span 36 23 [11,13,5,7,17,19,29,31] 28 6 12 :=
  span_of (c := 0x21084210884210842108421084210842108421084210442108421084218c23084210842108421084212084410842108410884050842021084284210842108109082108422084210846308c21085210e46108423084210c42108521484210a528484210a42108d308441086421084631884210842108421084210842101421084050842108421084108c2108c21484210842108429084210a461184210c421c842118c23084210842108421084210a421084610a449084290872108c698c42118429084210842108c210842308c62884230843908c42104421080a02808428421010a02842101421082208523084210842108421084210a4210842918c2108429083) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_12_14 : span 36 23 [11,13,5,7,17,19,29,31] 28 12 14 :=
  span_of (c := 0x2084210842114842108421084210842108421080a10842108421084210841084220cc2108c214842108421084490842308c31044210842108421084210842108421084210842108421084290832110842110421084210842108421084210842108421082308421108421084210822108421080a1010a108421044110422108420c421088421084210842108421084210842108421084210842108410842108421084290a42108580908821084210810908121084210808502421084210212084210842b10842108421084210842108421010a10842108421084210821084210a421084210841184c21442) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_14_17 : span 36 23 [11,13,5,7,17,19,29,31] 28 14 17 :=
  span_of (c := 0x210842108421084210808508421084210842108431042108c61084221108210842108421044210842101420214210842104420844210423084211842108524108421024210812048421024210142108420484204812104210842108421484210c56211082108421084110822108421080a1010a10842104420842108421084224842210842108421084210842108421084210842108421042108421084210842108e10942108682108443084211842108c21084290a421084631242118421084108421084323084210842118c630842188c2108421084211c42108c209841108430886) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_17_19 : span 36 23 [11,13,5,7,17,19,29,31] 28 17 19 :=
  span_of (c := 0x42088220842108421210421084210842088421084210842108421084210822108421082110474208421084210841108421084210842108421084210842104210842108462184210c4610842108421184210846104210842108421a088220842108421208821084220882108221084050142101421084108842104421082110c13184211842908421084210842108411108421042108421088210842108421084210842108421084210841104220884210842108421084210842108421084210842108431047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_19_22 : span 36 23 [11,13,5,7,17,19,29,31] 28 19 22 :=
  span_of (c := 0x1082210441104210842108c630a4211846108421084211842084430842208821084239184221042108863104224842118421085208842118c3908421884210823304263064211082108462108211104410842110421082110842028420280a10842108420882210821088230842118421085230842108c82108421084210842108421084210842108421084210821084210882108422084210a4210846308c13187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_22_24 : span 36 23 [11,13,5,7,17,19,29,31] 28 22 24 :=
  span_of (c := 0x63108621046310822104421908421084210842108421042108421010850842108421084210841088210842118663084630852109084210842108421084210421082208441021421084210841084210842108421084210842108482208421082208842104421082208842028421042108421084210842108423084210421084260882108472421084110842100842108421086010c210841108208841108611082210c6318d61084630842144c330846320842108421084210842108421084210842108421042108421084210842108c2108411084211042108421084210842108421084210842108421084210846304210987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_24_26 : span 36 23 [11,13,5,7,17,19,29,31] 28 24 26 :=
  span_of (c := 0x318c2318c422108420424210842108042108421084210c20484210821082210c421046318c63182108421084210a1084210840842108108421210844210841108410882108421084631a42b18c2b18584210842108421084210840842208421084084844210841084210882108421084210842b1846098b2088411084211cc1088261d88221086210c6108c621884b21010a1080a10842108421021088204210842421108421084210821104210842118c6118c2b0a7631ac6108c33084208c2108846184c11847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 28 26 27 :=
  span_of (c := 0x2048421008421084210842108421084210c2108410c4308862184631884312c4218c58842108421084210a10842108108821081084842108842104210842108421084210842308c316108421084210842108421084084110822108421084421082108421104210842108421088642108421084210842108421081088210842108421088421082108422084210842108421104635908421084210842108421021088210842108109088421042108422084210842108421105842108421084210842108210842108421084210842104210842208421084210842110c6118c1088421044210841184620847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_27_29 : span 36 23 [11,13,5,7,17,19,29,31] 28 27 29 :=
  span_of (c := 0x11084204840210842108421084210842108610242046318c231088421084210842108420108421084210843084210842108208482102842108421084210842100842108421086108421084210410844110c6208c6218c6304210842108421085084204842048108408424210842108821088211042108421084230d084210842108421084210842102408421081210842110441084210882108421084210846118c6318c2b21024210812108421081210240842108421021211044108421088210842108421084410ac611861308421184210846b18c21987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_29_31 : span 36 23 [11,13,5,7,17,19,29,31] 28 29 31 :=
  span_of (c := 0x886218c6b18c4308c635846218c631ac630866158c23044210842308421082209846108411087631882b1cc6210c2358c6118413182108421084210842842108121081084210242108421084210842110421084210842118d6b21084210842108421084210842102108421084210842108421084220842108421084211042308c1308c230c42108423c8421082208446108429087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 28 31 32 :=
  span_of (c := 0x118c6219084210840848420108421084210842108610840902108423188621045884214210842108421084210804210c021842108408421084210842108c608421085010a108421084210842010843084210840842108421084210842308c22188108421084210842142028421084084210810908421084210842210842108421084210c10842108421084210a1080a108408421081090842108421084221084210842108421084998c231846308c290842108c210842308c61184211084210842108420210a1084042842108421084210829087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_32_34 : span 36 23 [11,13,5,7,17,19,29,31] 28 32 34 :=
  span_of (c := 0x1021210c23042110484208440902608466108c610cc63084210842108421084210842108421084204242110842108421084210842108421084218c6918c6308421184210846318c23587431286218c631884318c61104631821084210842108428421084090810842102121084210842108822108421084210842122108421084210842142108421081084210212108421084210882210842108421084210c61a108421084210842108421084210210842108421084211084210842108421084210842104434866118c230a421084230842108c231846108469087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 28 34 36 :=
  span_of (c := 0x6318c431ca1290c22108611824318c730cc330842408421084210842120421084210842108421084211082110822108421084108841108420846308c2108421084210842108421084210842108109084421084210842108421084210842108210842108c210842308c42108221044210842028404280a10842101420844210842102211a421108421084210842101420284042842108421084210829087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_36_38 : span 36 23 [11,13,5,7,17,19,29,31] 28 36 38 :=
  span_of (c := 0x2409821384a42844131822090c43184210842108421084210842108421084204242108421108421084210842108421084210c2108421084210842108421084210842108121084210884210842108421084210842108430c46318463086610842108c2108423085611c4210a752042330cc109485084c610c21318c629842108421084210842108421084210842108421084210844210842108421084210842108421046308c3118421084210842408421084210842108420421210884210842108421084210842108420a42108423484210862318461084421084210842108084214202142108421084210841087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_38_40 : span 36 23 [11,13,5,7,17,19,29,31] 28 38 40 :=
  span_of (c := 0xc1204c1104a32882509022b18943186690c56318c210842108421084210842109081084210210908441088410484090842108420424204c63084210842108421084212102108420421084244110842108421084210842108420a66118c618842118421084631874214c40882518ca62108130484218c710842108421084210842108421204210840908421088221084210842108421084210842184630cc6318c6358c2318c61084218842108c63183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_40_42 : span 36 23 [11,13,5,7,17,19,29,31] 28 40 42 :=
  span_of (c := 0x424090a21084210842108421084210842108421084210842108421182409425204c611844308421084210842108421084842102108108484210842110842108421084210842108690842108421084210842109084204210210908421084221042210442108421082110961184630842308c210842108c210842308c2118740842428486304a2084a4110442184210842108421084210842121081084204242109021088410884110842108420844218c6308c4b08c6118621084210844210842108421084210842108421084210842108421084210842184210846118c23087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_42_45 : span 36 23 [11,13,5,7,17,19,29,31] 28 42 45 :=
  span_of (c := 0x4210948108426304c631846318c625894a1882108c42184210842248421084230a850884210842108121084210842108421084210842108423102131842108421084210842108421084210842108421084210842108442888420886218c210842108421084210848421084210806108421084210841084210842108421084210c6258c631094318c62088631842108421084331025184242442430482088c43108521082208c2218c1318c2308421084442084410842108085080a108421088411042108421081098c410842308421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_45_48 : span 36 23 [11,13,5,7,17,19,29,31] 28 45 48 :=
  span_of (c := 0x310253044221424212c23188625894a1286308c6310c41084210908421084210842108420184210842108420842108421084318c2310861084220e26304610904509846310c61148431894250c420842208542084211842108441904408c220884210842108421084210842108421084210842108421084211041110a6108c6108c22d294b10462108630842108421210842108421084021084210c21084108421084210842108630842108484210842108421008421084210c21084108421084210842104221882108441086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_48_51 : span 36 23 [11,13,5,7,17,19,29,31] 28 48 51 :=
  span_of (c := 0x608421288442088630841108421084240508409084021084210861084210842108210842108411884a5244a1284310a631886310a23108610871084240842121846290863188425284a52c4310841184221044118821086108426288410904621042304c62109221284210443104210842108484210840908042108421084308409084108421084210c2108424210812102421084210804300c210842108410842108421054208c6110421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_51_52 : span 36 23 [11,13,5,7,17,19,29,31] 28 51 52 :=
  span_of (c := 0x10442128210842108421081204210842108421084842108421204841a421084210842108108421084210842109084210842421082129224842108421090812108421008421084210c2108120484210842108220821084210842421084210840210c0210c0308421084210842084210842184210842088210a102109008421084210861084210842104420884209425294a4294a5294a4842108421210842102421008430084210c21084210842028410882104210842108424210842108042108421086108421084210821084210841084210842121084210804210842108421840842421082108421084108421104822104210842108821010a10842110422104210842086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_52_57 : span 36 23 [11,13,5,7,17,19,29,31] 28 52 57 :=
  span_of (c := 0x822188611886112842104425012a1054a488620884310c4208742988620842121084201804218042108421084218420484204842102b1894218c4a088494a94a1294a1882108441184410865118a430a42108484204842010842108421084210c2108120484210821886208c4908410842842102420108421084210c0308121084204842084118922528225294a524230842108861084210c21284251588630842108424210842108402108421084210c2108421084210821088348c291284a5054a1084110421088230842108838842409842108421084210210842108421084210908421084812102318c4208c63184225294252942508430882208c2208422106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_57_59 : span 36 23 [11,13,5,7,17,19,29,31] 28 57 59 :=
  span_of (c := 0x821210842100842108421084210842108430842108420d2a085415a810a1084210842010842108421084210861014210840508184214210842108042108421084210842184210842108420b290854150529565290a48421084210840210842108421084210861084210842102b0ac242108421084210084210842108421084308421084210832108421084210086010842108421084210c21084210841902421084210084300842108421084210861084210841888109080430806018042108421084218402181090416108421080601086010842108421806108421082187531424318c62184421094a5284a1094a124631086108462084) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_59_71 : span 36 23 [11,13,5,7,17,19,29,31] 28 59 71 :=
  span_of (c := 0x1886218c425294a5294a0284a1094a1294918c220866218c211094a52c4a52822589405282252443088420c82310c2321084204804210842108421084210842184204842042202462108425094252842529631886318c3310d631882212c4a529425284a12942088221842218461988621908421084210084210842108421084210c21084210842046210c4252c2a489424854b1094110c2110c23187) (by decide +kernel)

private theorem seed28 : checkOwnerSeed 36 28 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span28_0_5 (span_append span28_5_6 span28_6_12)) (span_append span28_12_14 (span_append span28_14_17 span28_17_19))) (span_append (span_append span28_19_22 (span_append span28_22_24 span28_24_26)) (span_append span28_26_27 (span_append span28_27_29 span28_29_31)))) (span_append (span_append (span_append span28_31_32 (span_append span28_32_34 span28_34_36)) (span_append span28_36_38 (span_append span28_38_40 span28_40_42))) (span_append (span_append span28_42_45 (span_append span28_45_48 span28_48_51)) (span_append (span_append span28_51_52 span28_52_57) (span_append span28_57_59 span28_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_0_4 : span 36 23 [11,13,5,7,17,19,29,31] 29 0 4 :=
  span_of (c := 0x46118c631084210840421084210842108421084214210842108414a42910840902108421082108421084211084210902108421148549485214a5294842312c610a421c44630cc610842108929089214842948422108421080842108421084210842108421421082084c421084210108421084210a0210842108428421044098c6118421c827118421085408424084210421084210842110442108424084211485290a5294a52108c299c46308439905414a5214852152522485294a5210881084210421084210842108421084210844210842694a4421084042140421084210842108421084284210861486) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_4_6 : span 36 23 [11,13,5,7,17,19,29,31] 29 4 6 :=
  span_of (c := 0xc21108421084210842021420210a1014210842108421084308c3318c291084210210842084210842108421104211084210842108842148729485230ac21484231044210822108084210842108421084210a108421082208921185210e42308c6318521084290a5210a4084a8421021084208821084210842108421088421084210844290846a1042210440421084210842108421084210a10442104130cc42108221080a02108421084210842108428411082208c21086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_6_8 : span 36 23 [11,13,5,7,17,19,29,31] 29 6 8 :=
  span_of (c := 0x308c210846308c210a429585290ad29ca52118c6188c6108c61c8a420884210140508405080842108508420284210841164710884210842108404210842108421084210a108421084210422c884210842088404210842108421084210a1084208842084234842112f2210842102108421084208421084221084210842108421084b49123421084204210842108410842108442108421084210842109295a48842088421024042108421084210842108508421022084222484221084210842108084210842108421084214210842104410895a1084210842101084210842108421084210850842108211a442108421080842108421084210842108428421084108d23487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_8_12 : span 36 23 [11,13,5,7,17,19,29,31] 29 8 12 :=
  span_of (c := 0x4210842308461184631084210842108421084042108421084214210442088420842108421484210a4294842908c6211042108421082210440421084210842142108420844108421084230846210842108421084042108421084210842142108410842108461984610843910c411842108c611842308540908421084204210842108410884210842108421084210884210a52948c495826108c63184608443086c6208c210842b08c210a4294a5290a96318c2118c6308c4210821088204240842108421084210842421084210846104c60d04230842104c21884290a5294842b4a52948432108421084210842021084210842108421421084210841084218cc2118420847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 29 12 13 :=
  span_of (c := 0xc210c842108421084210842108421084210842108421084210429108421082110842028420280a1084202842104411084208841484211862210842108421084210840421084210a0284210842108410842108421084290a842048421084210210842108420884210842108421084211084210854210842108421081084210442104421084212042108421088421084214a442108421044208210842104210842108442108822084210884210842c1108410842048411042042108421084210a108409021084421082214c8421084210842108421080a02108421085084210840844210842108444108420882210841108404210a0210842842104421022108421084298852a1084210842108421010842108421084214210842084210842108642108221042108408421084210842108424210842108421085214e210843) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_13_17 : span 36 23 [11,13,5,7,17,19,29,31] 29 13 17 :=
  span_of (c := 0x3084210842108c6108c208cc630a4290a429584611ac608842084261046108642110842108421084210842108421084210842108421084108440884610842184842108421084210842108404210842842108421084208421084210842308c210a4294a51118d631842304c130421104229c846108c4208c2108461886210a42958529188421084210842108421084202108421085084210840844210842108223988421084210842108421044042108421085014110822104210842108423184219823304c5084c11c84210842318422108421084210842108421084210842108421084210842104210846118c6318521485214a52308661584211861308a10887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_17_20 : span 36 23 [11,13,5,7,17,19,29,31] 29 17 20 :=
  span_of (c := 0x1084410846108c4310c210846308c210846148c421084210842108421084210842108084284210842088210842108421084210842318c630842318a2108421084210842108421084210842108421084210842108c215c41304742104211842318823084210cc23084210a5230c4630cc6108411589108422084742484210842108c41090421084210842108421084210842108421084210442108410842108421184809084210842108421084210440421085012210442108210842108421084211904210842108421084210841108084210a1082210822084210842108421084630a421085215842318c31844209c23304210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_20_23 : span 36 23 [11,13,5,7,17,19,29,31] 29 20 23 :=
  span_of (c := 0x10842108c2108821108431042108c411842148c42110441084211042108220884210442101411084110821084210842108421084210ac2118c430461104c2b14410882108e461184410842108c4118c21184631ca29084214884210842108421084210842108421084050842108421042108421084210842108461089208cc23082108421088421084210842108421084210842108421084210842184221d84411842108422104630846118c625852148c21584610ac108c2109c21304210843) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_23_26 : span 36 23 [11,13,5,7,17,19,29,31] 29 23 26 :=
  span_of (c := 0x411046318c6204c6084284210842108421084210084210842184210842084210842104221044318c6348c6318c63182631846318410842288c4209821084c110874108861104621084308c4218821084642108421084210842108420212108421084210842108410842108421084210842108423086211846198c231a2309a22298a308461084a60d046210c4218c2208843084611866308c614a43118c6309082108421084210842104210842102108484210842108421084210842108423084130a6108422108421084210842108421084210242108421084210842108a1084610843) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 29 26 27 :=
  span_of (c := 0x1104111886310c631822310c631846304c331a564210842108421084210842108108821084210842110841084210842108421084210842108c14210842108421084210842084210842108421084210421084210842108421084210842108c1304223042114422084c2108421084210842108421084210842108421084210842104211047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 29 27 28 :=
  span_of (c := 0x31044308c632028421084210842108042108421084210c21084210841082120c842108420424210842100842108421084308420484210420848418c4210c2318861042108421084210a10842108420421084084302109042108211082108421084210844918d6309084210842108421084210842102408421084210842210421084210842108421084210842118c84210842108421084210842108120421084210842110821084210842108421084210842108c6319084210842108421084210821084210842108421082108421084210842108421084210842318c230845304c2108c2108421084210842108421084210842108421084210842108c6308c11087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_28_30 : span 36 23 [11,13,5,7,17,19,29,31] 29 28 30 :=
  span_of (c := 0x23084230886210d6318c410421084210a101421084210812100c0210c21081090840882108821104210846318860842108421084210a10842108121021084084842108441104211042108421084210844119084210842108421084210842108408421084210842110441084210842108421084210842398c6318c2b2108421084210842108421084084210842108121104210842108421084210842108421084290461121022108420882210821084210842108421084210842108421084210842084261042298c22098e6084c31047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_30_31 : span 36 23 [11,13,5,7,17,19,29,31] 29 30 31 :=
  span_of (c := 0x312421084204210842108421084210842108421210908318c130442108424084204210842108421204210842421210812042148c6108c6104c108421084210842210842108481021084210908484084810842108821084420a46318c6b084630a46118413086110cc2b0422108213184608842108420421084210842108421084210848422084230c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 29 31 32 :=
  span_of (c := 0xc4318c620442108421084204210848108421084210842421210210842108c610886118c108421084210842210842109021021084210908484084210842110421084420a8108421084210842108842108421084084210908484084210842110421084210846258c4b884630a4211c461084210842108421084210842108421088411044218422042108421084210842108421118c6118c210842108441088410842210840421084284210842088410421084210842118cc610856318c214c423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 29 32 33 :=
  span_of (c := 0xc6108421204084210902108421084210842108484240886318c110842120421081084210842108421084210908481084210852218423184630421084280842108842108481084204210842421204210842108421084211082918c631ac210cc63084611842108421084210842108421084211082210441108420884084210842108421084210844630442108421084210842108422108420810842842108411084204210842108421084c6358c3108c33088420884210442021084210842108421405084208842104108892318423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 29 33 34 :=
  span_of (c := 0x6308421204084810842108421084210842108424210846318c5148c6108210844108842108421084084210842108421210842108421084210846308c4348c63182108421084210842108421408421084210812108421084210882210842108421084210c6908c610c42348c2b186231a4210842208442108420844210808421085084210841108208421084210842630c6210ae221084210842108404210842108421085084210842108410421318c23184231a6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 29 34 36 :=
  span_of (c := 0x4134842088a11922630421084421084210842108421081084240848421084210842108421084231422084c609a46108420884210842108421044210842108421084210842210842108421084210842108421086b0cc6108421084210842108421084210842108421084210842108842108421044208442108421082218c61084210842108421084210842108421084210842110842102108421084210842108421084c61084210842108421084210842110842108421084210842102108421084210842108421148e6308d2318d23084231084210842108404210842108421084214208442108421041348c2310842108084210842108421084210a021421084210821087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_36_38 : span 36 23 [11,13,5,7,17,19,29,31] 29 36 38 :=
  span_of (c := 0x4c5094c110842108421084210842108421084210842108421084210842890c11084210842108421084210842108421084210842108421084210842108a111423898a1318c2098c230846104421084210842108421084211044208440504411082108822102409084084240908110c46118c630c22108421184610843b04221042230446084c609844894c1248c630cc609ac630a4710842108441088421084210842108421084210842108421084210842108420481308c630844208842108420884050842108404284050842108410884090842084210826308461087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 29 38 39 :=
  span_of (c := 0x18421084210842108121084090842108421084210846304c1084230884210842108421084210842108421084210842108421090210842108422844108426318c6308c63084210842108421084210842108421084210842108421042121084210842108421084210843084610842108421084210842108481084210810842421108421084210842108421084210860984310842108421084422084210842108421084210842108421084210842108420ac6118c210842118461087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_39_40 : span 36 23 [11,13,5,7,17,19,29,31] 29 39 40 :=
  span_of (c := 0x184210842108421084210842108421084210842108421104109446084c629821288c6308c21084210842108421084210842108421081210842120442108421084210842108421086304c6318c63182210842108421084210842420842108420214210842108421084210842108421084308661084810882110822108421080850140501421042110841102421021090243084221084110442104421080a028420284210822088420884210812044130a42108c421084210842101084210a1010a10842108421084210561887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_40_41 : span 36 23 [11,13,5,7,17,19,29,31] 29 40 41 :=
  span_of (c := 0x11084210842108421084210842108421084210842108451042110ca60942509822398421084210842108421084210842108108424210908121084208421084210842108411846318c6318c4b18421084210842108424090841084210808428421084210842108421084210842104235842308c21084422084210842028405084210840428405084210841088408842108c6b186) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 29 41 42 :=
  span_of (c := 0x4c210842108421084210842108421084210842108421142709861198212444131c46b1ad6108c690842108421084210842108421084210840848424082108484210842108421084210861184230842108421084210842121084084210840842181084221084210842108421084218c6118421084210884411082104421080a028420284210841108420484210812184221842108422486) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_42_45 : span 36 23 [11,13,5,7,17,19,29,31] 29 42 45 :=
  span_of (c := 0x21142208441194c6384c2b08c63189231896318c6310c615084108c230842108421d421088431186231a2631842108421084210842108421081084210842421210842108210842108421086118c631846312c6318c6310c6118421210421084210842108421084210842108421084210842108421084118423084211071288421084210842108421084210842108421084210845884c33c426108b1094c2918c61084210842108421084210842108421021090842421084208421084210842108421086108c6308c21184414842108421084842108421084210804210c21084108421084210842108420846110c2118c2108421107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_45_47 : span 36 23 [11,13,5,7,17,19,29,31] 29 45 47 :=
  span_of (c := 0x842208421298c1144c6318c6158c491294b18c2b1884b084210842421084210822104421084210822088420842108421084210c231842208c2108421d82508425388c6104c210842108421084210842108108424084242108421084841084210842104530842108421084210842108421081084210849021210842104210842108421086b18c6258421484210842108421084210842108420421084902121084202421084210842108421246110c220842108421204842088421044021084210c208841108211042108421082108c221882310421086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_47_51 : span 36 23 [11,13,5,7,17,19,29,31] 29 47 51 :=
  span_of (c := 0x11044211441108c6318c511894a4a42108421082108421084210821084210844211050842108210842108424894a58c631884310c430842208c21c4271084491826318c6318463185224894a5846318c62104210908221084210841108060108610841104421042108421084148c6108821084388821084a2184c1354c5308c63189491294b18c6318a431846308441184230e2608425084230888530882108421084210842108421084084210842121084842108410842108421084308c630a4210842108421042110421084210821084421085084210821084210842108414844b1844110c231882208c6308c41086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_51_52 : span 36 23 [11,13,5,7,17,19,29,31] 29 51 52 :=
  span_of (c := 0xc2108421084210842108421084210842108421084210892108c2108421084210842102108421084210842121084210848420842084210842108421021084210842108421084842121084210421042318c63184625294a4894a58c2108421084210842108420421084210842109084842108410842108431896318c62104212104210844110421080a1084050142110421084420841185) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_52_53 : span 36 23 [11,13,5,7,17,19,29,31] 29 52 53 :=
  span_of (c := 0xa2292211084210842108421021084210842108421084842109084210821084b0842108421084210840842108421084210848421210842104210882484210842108421084204210842108421084842121084210421108410421084210842108421021084210842108424210848421082108442092108421084110842108108421084210842121084242108410842210610842108411042110842102108421084210848421210842104210884124210842084210844210810842108421204242109024210821088210d21084210421084210842108210842108422108428421084108422104a4842108410882108421084208421084210884211210842104210884129224895108421084208421084210841084210842110842142101420842110821242108421084210842108408421084210842109084842108410842210510842108421084210842042108421084210848424210842084211082169425042421084110842100c21008421086100c21084110421084212922104842104421084210842108421084210842104421082087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_53_56 : span 36 23 [11,13,5,7,17,19,29,31] 29 53 56 :=
  span_of (c := 0x49084210842108421084204842048421084210842114e1318e61184234c462584495294a4844a584310882318422086609c26310421084210842042108421084210842108424210908421082184290882118910884108421084210842084210842108422108421084284108420a4495294a4842258461108225882208c3b0426314c2108421084210210842108421084210842121084842108410c2318453084210841104211084210210842108421084242109084210821084408c291294a5292112c611842208c6308822187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_56_58 : span 36 23 [11,13,5,7,17,19,29,31] 29 56 58 :=
  span_of (c := 0x2088421084204210842108421084210842109084210846108423184210442108420424084210842108421084242409084210820894a4ac224852112949129490842108421084204210842108421084210842481210842104218c630908421084210806010842108421084210c210842108410c4308441c8a1308421084204210842108421084210842108484242108418c63184210841108211084210210842108421084210848424210842104218c2252522484108421084210842108420842108842108421404210850420214a5242258c230886218c41106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 29 58 59 :=
  span_of (c := 0xa22108420421084210842108421084210842122084811e42108420421084210842108421084210842481090840ad39084210842102108421084210842108421090842420422205230841088421081084210842108421084210849021210842102108210882108422084108421084210842108442108448421083ca429442108421084210842108210842108842108421084210842290a210842108421084210842084210844210842108421085081442108821084210842108210842108842104421084210a1028842108421084210842108210842108842108421084210a024b48429084210842108108421084210842108421092042421084045690842108421084204210842108421084210842481210842106111084090842108043008421084210842108430842108420c242048421008421084210842108421084210c2102420722210840300c2010842108421084300c0308409081107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_59_71 : span 36 23 [11,13,5,7,17,19,29,31] 29 59 71 :=
  span_of (c := 0x84204210842108421084210842108421084842118d6098c2912921125225221084210842108411084110842108411084210841225294a524215cb2308723484230892a52c1084210422108410842108421084421084211082125294a4894a4a94912d4b18c62527210842308c21129125294912949129225896318c63187239ac6304421084084210842108421084210842108484212108148c49082108421084208421084210842108421084421085084122214ad225294a5242150943084620ec6318c6350c6108921129090a9425292108961184230883908d211846318c4a5292a4894a489491296318c6318c62184) (by decide +kernel)

private theorem seed29 : checkOwnerSeed 36 29 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span29_0_4 (span_append span29_4_6 span29_6_8)) (span_append (span_append span29_8_12 span29_12_13) (span_append span29_13_17 span29_17_20))) (span_append (span_append (span_append span29_20_23 span29_23_26) (span_append span29_26_27 span29_27_28)) (span_append (span_append span29_28_30 span29_30_31) (span_append span29_31_32 span29_32_33)))) (span_append (span_append (span_append (span_append span29_33_34 span29_34_36) (span_append span29_36_38 span29_38_39)) (span_append (span_append span29_39_40 span29_40_41) (span_append span29_41_42 span29_42_45))) (span_append (span_append (span_append span29_45_47 span29_47_51) (span_append span29_51_52 span29_52_53)) (span_append (span_append span29_53_56 span29_56_58) (span_append span29_58_59 span29_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_0_6 : span 36 23 [11,13,5,7,17,19,29,31] 30 0 6 :=
  span_of (c := 0x21084230842158c294a5294a9294a5290a42318c61186218e42108621085618a5294a523125294a4610826b18c610843108461084294ac294a5294a549525214842a58c610a461c843308c21086210a9211a529084290a42a084411010902108421084210842108421411082084c2308c2188723084230a56084210841084210842108421084210842210842121221084210842084210842108422088421084240842690a52a525294a4290846958e231084210808421084210842108421084210a1084210461d882210108421084210842108421084210850842104230842148461484294a4210a4294ac2308c21187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_6_7 : span 36 23 [11,13,5,7,17,19,29,31] 30 6 7 :=
  span_of (c := 0x1842108421084618a5494a9295a921585214843210442088210880842108421090210842142084211084108a3148c290c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_7_8 : span 36 23 [11,13,5,7,17,19,29,31] 30 7 8 :=
  span_of (c := 0x442108405080a108421010850822108421084108822488421084210842101084210850808508421084210842124210884210842108420210842108421084210a108421084210421124421084210842101084210842108421085084210842108210894204842044421010842108421084210850842104421042108d21d29225292252472484221084210842108404210842108421084214210842102110844a1084108842108404210842108421084214048842108110844c1044210822108084210842108421090214210822108210846a1084108441084404210842108421084210848421084410844a10842108421084042108421084210842142108420882108c421082210442028084210842108421084280910442084239084210141101084210842108421084210a10841104211684208842021084210842108421084210850142104211c4211042102108421084210842108421084242108422447) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_8_12 : span 36 23 [11,13,5,7,17,19,29,31] 30 8 12 :=
  span_of (c := 0x210842218c6108c61184210a4214a4224ac210852318d230862108419084231846108c21084210a421508421084210210842108421042110842108421084210842210842908842108421081084210821084210842108842410421084211084215852108c2318c2308c20844390844304c211862308421c8429c8462108421084084210841084210842108428108421084210844108a521086219884210842108421080842108421084210850842108420842108c2088c20884210842108421024210242108421084210842108410c846308c21184210842148429481694a4210a4630c42918421887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 30 12 13 :=
  span_of (c := 0x4110842148421085210852a10242108421081084110821084210842210842108441108421084214a84210842108420421084208421084210884210842108442108421085294a52a10842208121081104210821084210842208842408421084421084214c5421084210842104420284050108421084280a10841042210842108421d084210842108421084210108421084210a10842108420842108421084210a882084420842108108421084210842108421410842108421085118a2410842108421084210842108421084210842108421085110c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_13_17 : span 36 23 [11,13,5,7,17,19,29,31] 30 13 17 :=
  span_of (c := 0x1104210842108842108822084208842101405084050842104411084110842104431066108c61184210a4214a423186211088220842104421082208808421084210a028421042108421084210842304c108441104210d0421084210888410882108421080a10142108421010a104421084210422104630cc2118621884214842148462108421084210842108411044042108421405084208811084210842108463084210cc2288210842108e4221842108c2108421084230a5298a52b0ac611a5230846098210982208e4210842110863084330862108521085211856108423184311044108421084210842108421084210842108421084210845094412887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_17_19 : span 36 23 [11,13,5,7,17,19,29,31] 30 17 19 :=
  span_of (c := 0x624842118c210848421042108421084208442108420284042842108420884108842084610842118421185294a52998c6198561184219821188d10847490842318421088210842308421608421084210842108420421084208421108421084210884210842108421085294a8421084210842108421021084210421088421084212042110842108421084294866358c42108421084210842088411080842108428411084208421084210842108c610441096c2308c28847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_19_22 : span 36 23 [11,13,5,7,17,19,29,31] 30 19 22 :=
  span_of (c := 0xc2110821084421084210842108421084210842101421084210842108821084210c620846108421044210a5294a5131884210842108421084210842108421010850842108210842108421084210842118c6318620844630c21114610864611044108421084221066108c610c421184211844318421082130842108421084410842108421084210842108421084210842108c2084e210423908c22084210842118c630842308c210852118c21184210852318c21084210842108421084210842108421084210842108421044610842108421084210842108421084210842108421084210846118421887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_22_24 : span 36 23 [11,13,5,7,17,19,29,31] 30 22 24 :=
  span_of (c := 0x18c2310449104210842108c1318423184310846108c211a260882109821304210842610e46108a610842318c6108c2108423084214a563108421084210842108421084210442088421084110822084210842108421084210842998c4210842108421084210842108421080842842108410842108421084210842108c33186310c2208425288d11047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_24_26 : span 36 23 [11,13,5,7,17,19,29,31] 30 24 26 :=
  span_of (c := 0x4310c4210884210442088421084021084210842108430841108210842210621082208c6310c614cc21584610846118521108421108210442108221082108421021090842208421084210842108421084234421084223182608421104a21c8822108621084118210a10842108421084210842108421084210842108211042108410886218c4350421086210856b18c6210842108421084210842108421084210842108421042108421084210842108421084421084211082110421084210822104420284208441084210842108421084210842318e631c260842230453184c28843) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_26_28 : span 36 23 [11,13,5,7,17,19,29,31] 30 26 28 :=
  span_of (c := 0x431044358c23188211882b10c608421084210842842108421084204210210848421108421044210422084210842118c6118c6318c6318c2b18c1318663184610826194a230842108421084210842108421024210842108421084210c76308c6b0a8440508421084210842100842108421084218421084208421088414c421086b18c1298c2318c6304c631908421084210842108410882108421084210842108410842108421084210842108421085631821198273082210423304421084210842108421084210842108421084210842108c308a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 30 28 29 :=
  span_of (c := 0x86318841508242108421084210842108042108421084218421084210821042220842084630421084210842112108421024210804210c210242044410821108211042108c43108631846319081210842108421084210842108408421084210842210421084210842108421084210842108c631864b21084210842108421082110421084210842108420842108421084210842108421084211cc618c21184e60984230423088d110c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_29_31 : span 36 23 [11,13,5,7,17,19,29,31] 30 29 31 :=
  span_of (c := 0x118c21084210810842408421084210842108421090848420c61182210842109021021084210842108421084212109084210410cc108442108421084204210842108421084210908484210820842308c630846258c608421084220a02108422108421204210210848424204811042110422084210842110c6b1846318c6318c6b04c6184e108ec611842098c1308c110c3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_31_33 : span 36 23 [11,13,5,7,17,19,29,31] 30 31 33 :=
  span_of (c := 0x6312c1298c2a98c23582611846318c6304d6118c6308661085610842108421084410884108842088404210a1084110841104420421084210842121ac11084311856308223084310ec6318c6212c63042108442120421084204210842108421084242108481084210842208d631846118c431ac10842108421084210842108422408421084210842108421084210882108421084210844108c108421084210842108421084210884210842108421084211084210842108421084210842108611cc2308c610866908c330842148c33084410844110842021084210842108421421084210842108421846118423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 30 33 34 :=
  span_of (c := 0x18c6218c630422108481084210210842108421084210842421084210842108c6308a10842108422108421084210210842108421090842108421084210842118e61184621821084210842108421084221204210842102121084210842108442108421084210842142108421084210842108421120421084210812108421084210842210842108421084210c6084210842108421084210842110842108421084210842108422104421084210821108221046b0842108424084210842108421204210842108421084210884210842108421084210842108421084308c6118c2118e211cc3108442084221082110842104404210842108501421084210840842108421108c31908411084210842021084210842808421421084210842108109c46118423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 30 34 36 :=
  span_of (c := 0x318c6318c1108424084210810842108421084210842121084210842108c6310c20842108422108421084210210842108421084842108421084210842110210842108442108421084804210842108421210842108421084210842318c2308c6318c1084210842108421084210844210842108421084210842110841104421082210842088230cc611846308c6108c6108c61884221042110842088420882202108501084280a108421084208210842108842110841108211084210108421084210a10822104421084210212044331846118423087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_36_37 : span 36 23 [11,13,5,7,17,19,29,31] 30 36 37 :=
  span_of (c := 0x14c6884c60982608841108421084210842102108421084210908421084210842108451042108842108421084210842042108421084842108421084210842108c109846104662c42108421084210842210442108421084210842108421084421084210842108421084210c631842108421084210842108421084210842108421084210884210842108421084210842108421086308c6118c2118c21084210882110842108421084210808421421084210842108108421084210842630c42110822088421044210440421084210842140508421084210410842108846318c2308c210c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_37_38 : span 36 23 [11,13,5,7,17,19,29,31] 30 37 38 :=
  span_of (c := 0x421098c21985608421108a6314a1314c2108421084210842108421084210842108421084210844210842108421084210842108421846318c6318c63084210842108421084210844210842108421084210842108421084210842108421082918c3388421184210846198c231084210842028404280842808508421084210842087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 30 38 39 :=
  span_of (c := 0x14250884210842108421084210842108421084210842108421102530ac2b8442108421084210842120421084210842108421084210842108421084509822288c531842108421084210842108221084210842102421084210902210842108421084210842109614c46308c610c421084210842108421084212042108420421210884210842108421084210842108420a42108421084411084210822108421084210842108421084210842108421084210843084210862318442108421084210840421084210a1084210842108421044308421887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_39_40 : span 36 23 [11,13,5,7,17,19,29,31] 30 39 40 :=
  span_of (c := 0x184c3284c1304c210842108421084210842108421084210842108421084210842108c1294a110441318c21084210842108420884210842108421081210842109042108421084210842108421086318d230a46308c610842108c210842148c3110842108421084202108421084284210842108421084218421187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_40_41 : span 36 23 [11,13,5,7,17,19,29,31] 30 40 41 :=
  span_of (c := 0xc1284c511866088260884224842108421084210842108421084210210908421084210904210842108421084318c61084210842108421084210842108421081090842121084208421084210842108421082108421084210842108421084210842108409084210902210842108421084210842108431846118c2358c63184210842108421084811088210841101085084210842108421084210842108420a463184210884210842108421084210842108421084210822108421084210843084211842108444108421014210108421084210a1080a028421084210863187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 30 41 42 :=
  span_of (c := 0x184110842108421084210842108421084210842108421084628822084221884210842108421084210842108421084210842108421084210842108a51082610842108421084210842108421084204212108421204212084410842208821082b18c611846118c2318c210842108421084210842421081084204210909022108411084204812108420484218c210842108421084842084410842021084284210842108421084210842108108a46398c210846108421108421084210842108421084210840508421084210863187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_42_45 : span 36 23 [11,13,5,7,17,19,29,31] 30 42 45 :=
  span_of (c := 0x10842508423084212084131842108421084210842108421084204210842421204842088211042108822084218c630842108421084210842108221084210210848422090812104210842108421084210c630846318c631886318421084210884210842108421084210842108421084210842108421084118c4108423084210873184c6298c288422298a61184631ad6318c231846308c6208421088210842308c611a6308421084c1084c1084c1118463184210842108421084210842108421084204242109084210821084210842108421084218c2308461084621882108421184210843118c22086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_45_49 : span 36 23 [11,13,5,7,17,19,29,31] 30 45 49 :=
  span_of (c := 0x45130cc110842108421084210842108421084210842108421084210845184a61084210842108421084210210842108421084842109024210421084420c6318c23185629294a48c6118c231842108423084210842084213084238822304c21184210842108421084210842108408421084302108481208821084210842108439842108421084210842088421084084210843021084842108210842108421084218c491242b18c631ac6218c2118441084230843b042108421198c5084c6308c631824b18c2918c2088823084210846108421184614441294221042609426108c6158c6308c225886218c631086108c220842118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_49_53 : span 36 23 [11,13,5,7,17,19,29,31] 30 49 53 :=
  span_of (c := 0x5084c6088c130a431484630494a4894a48561084210842108421084210810842108421084242109084210421084420c6318c6318c2318c621066118c4b0857318462484630842108421044110442108408421084210848421090841104210842108630a54a4a92258c6312c210842108484210842108402108421084308421084210421084210863188691846208421984108422284c5118c6118c21084210842108211084210210842108421210842421044108421088210d4a9244a5244b08c6318c6218d2218c6108421c44489041104a5098c6104c2b18c4a4892098c6318c4204c711082208421106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_53_54 : span 36 23 [11,13,5,7,17,19,29,31] 30 53 54 :=
  span_of (c := 0x10884210842108421084210842108421084210842108450944210842108421084210842108421084210842108421084528842108421084210210842108421084210908421084810904248421084210842042108421084210842108484210848421042164210842108421084204210842108421084212108424210842104212421084210842108421081084210842108421210842421084210841104918c490842108210842110842042108421084212108421210822084210882529491294a4844a484210842108421084210210842108421084302109084210422084410921084210842108421084084210842108421090842420484108821104a8842108481210842108402108421084210c21084110841084211041084212108421084210084210842108421842108421042108441082108442108421084210840421404210850842108421084220c22907) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_54_57 : span 36 23 [11,13,5,7,17,19,29,31] 30 54 57 :=
  span_of (c := 0x9426198c610842108421084204210842108421084210908421210841108118c2318c291244a5294b129290842108421084210810842108421084210842421090842104210c6118c22188210843a8c231044210842108408421084210842108421084242108884210831ac6b089231844912929529630846308c611842121084210806100842108421084210861084210821084210421084290425118c6152c2108421084210842108108421084210842109084212108420842108630842108420844210840842108421084210848421090842104220843184490a94a5292a4a46308c6110c2108421184) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_57_58 : span 36 23 [11,13,5,7,17,19,29,31] 30 57 58 :=
  span_of (c := 0x4c6118c6318c210841108421081084210842108421084212109024210841086112d49484215254a5294a4842108421084210810842108421084210842121204840428210c6118c2218421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 30 58 59 :=
  span_of (c := 0x442108421081084210842108421084210842421084211a4210842042108421084210842108421084242408484184210842102108421084210842108421084242408484205290842108421084084210842108421084210848441090811084148421084210840842108421084210842108484810908421041184208821088421081084210842108421084212120424210841052084210844210810842108421084210842121204242048410520842108421084210421084210842208422108421421084104210ad294a729042108421084210842108210842110842108421084210842294a42b0a42108421084210210842108421084210842124084242108218421084210842102108421084210842108421210842421082084210842108421081084210842108421084212120484210820ad242108420424201804210842108421804308420484210415108421021210084300842108421084210861021210820a842210841100c2010842108421084300c0308411041483) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_59_64 : span 36 23 [11,13,5,7,17,19,29,31] 30 59 64 :=
  span_of (c := 0x184631846084421081084210842108421084210842109084212054a485108421104210842084210842108442108421104210929210492a5294a5292098c631842108408421084210842108421084210842121090620c462d8c6308c4a48c4a524491294a5292252461084621872112c63185630a44952522484224494a5852318413088619845b1846104421084204210842108421084210842124084210908218c6112949089495294a525610ac6318c210842108408421084210842108421084210908484210622108421084021084210842108421084210c21084210621872158c2318c6318449529224892a5894a529231846308c41087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_64_71 : span 36 23 [11,13,5,7,17,19,29,31] 30 64 71 :=
  span_of (c := 0x2318c615254a5244a52922484224a962529231846158c631846084210842084210842108421084220842110842108a9491221084210842104211042108421084421084210842494842a4a94a4a21088210842108220842108421084420884210842614a44b18963186) (by decide +kernel)

private theorem seed30 : checkOwnerSeed 36 30 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span30_0_6 (span_append span30_6_7 span30_7_8)) (span_append (span_append span30_8_12 span30_12_13) (span_append span30_13_17 span30_17_19))) (span_append (span_append (span_append span30_19_22 span30_22_24) (span_append span30_24_26 span30_26_28)) (span_append (span_append span30_28_29 span30_29_31) (span_append span30_31_33 span30_33_34)))) (span_append (span_append (span_append (span_append span30_34_36 span30_36_37) (span_append span30_37_38 span30_38_39)) (span_append (span_append span30_39_40 span30_40_41) (span_append span30_41_42 span30_42_45))) (span_append (span_append (span_append span30_45_49 span30_49_53) (span_append span30_53_54 span30_54_57)) (span_append (span_append span30_57_58 span30_58_59) (span_append span30_59_64 span30_64_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_0_5 : span 36 23 [11,13,5,7,17,19,29,31] 31 0 5 :=
  span_of (c := 0x621984310a52b0a5295256a102408421082210821084210842210841108421090213125494a5210ad6318c6118539084611842118521524294a54a4a5214a5495846110821081084210842108421084210842108424210842b1876308c214e92b1252a4ac29529294a4215252b0cc62084204210842120421084210842108421084842118c39104204210842108421084210842108421084842108c21484214a4624852a4a5294a4294a92a48c23104210210842120421084210842108421084242108d61c8c214452b0a52a4a9288a9294a421585130ac71187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_5_8 : span 36 23 [11,13,5,7,17,19,29,31] 31 5 8 :=
  span_of (c := 0x31846118c23087294a9494a52a4e52a4a52908c421084210421021084210842108421084210908421084210896210842104410210842108421084210842108484210842108c33184630ec2308c61184630a9294a5495254a4a52a1084090210842084210842108421084221104210842108452118c6318d610cc39108211014210808421085010a108421080850822104231a46118c614a5294a5594a949528420421084210421084210842108421088441084210842290867190842104210240842108421084210842108424210842108463184410840842108421084210842108421084210908423047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_8_9 : span 36 23 [11,13,5,7,17,19,29,31] 31 8 9 :=
  span_of (c := 0x121042108421080a028405080a10840501421084410921084221084210822088084210842108421084244210842088410846210842108410810842108421084210842109084220842108422488421084210820421084210842108421084242108421084210895912b4910842108108421082110841084211082110842108421088421128421084084210842108420842108842108421084210842110894a5295a567211084210842104204210842108421084210842421084108842112842108421082102108421084210842108421211042104421089421084210841081084210842108421084210908421084210844c204210842108408421084210842108421084842108421084225084210842084090210842108421084210842421084210842292842108410810842108421084210842108421210842108451088420840842108421084210842108421084842108422504210842102109021084210842108421090842108423884210842042108421084210842108421090842108448887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_9_12 : span 36 23 [11,13,5,7,17,19,29,31] 31 9 12 :=
  span_of (c := 0x42110c6118421108421084210841081084210842108421085042108421084210842308521089290a5214ac6158c611ac421084210841084084210842108421084210908421084210842358c2210821084210812042108421084210842121084210842118461c4c39088130862108c23084214a42a485130a52b18463046610441098421084210842048421021210842108421084210863918c61184210e44210842108410810842108421084210842121084210842108423084218a42948542108421021084210842104210844210842110421084210884224a5294ac2318c3308c23084210842108421081210842108421084210842108428987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 31 12 13 :=
  span_of (c := 0x1084214a52148421c884210842108421042042108421084210842421084210842108421086210852910842108421081084210844108411084210844108421084221084210a52150842108421081084210841084210842110842108421084221084210a84210842108408441088208421084210882210842108821108421085694a542108421084210821081084210842108421210842108421084210842111042108221084108408421084210842108424210842108421084214c8421084208421081084210842108421084812108421084210842a108421084108420421084210842108421084842108421084211084210421084210210842108421084210908421084210842304d120842108421084210842108421084210842108421084310842108421084210842108421084210842108421087210842108421084210840908421084210842108421847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_13_15 : span 36 23 [11,13,5,7,17,19,29,31] 31 13 15 :=
  span_of (c := 0x8421084621843108469044210a522108421084210840842108420842108422108421088210844210842108529049630cc29188421084210842084204210842108421084212108421084210842118213142108c421084210842108421084210842108421084210842184c11184210884110842108406080a10842108085080a1084210824108231846118c2188512525294a52a508421084210842104210810842108421084842104210842210842108512108441084210842084204210842108421084842108211084210842098c63084631826084610847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_15_17 : span 36 23 [11,13,5,7,17,19,29,31] 31 15 17 :=
  span_of (c := 0x8421084211886118421184610844b085290a842108421084210842104210210842108421210842084421084210842108c6318c61108421084210842084204210842108421084242108421084210842118c108a82108421084210242108421084210842108421084210842118410842338c42110421089611846308c23108421084210842102110840842108421084842108421084210842108421585294a52b1ac63184421084210842108410840842108421084210908421084210842108421484330461084210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_17_19 : span 36 23 [11,13,5,7,17,19,29,31] 31 17 19 :=
  span_of (c := 0x42084211842108c610c46188c24208421084210842108409042102108421090842108421084210842108421085615252a1084210842108421084210421021084210908420842108442108421084210842b18b6310842108441084210842084204210842108424210842108421084210842118c3210842108421082108421081084240842121084210842108421084211a42184210842108423a08421084211086118421184610841148549189341084210842108421084208420481084210848421084210842108421084111822308e131084108421084210842108421084210842108421084210842108e1304220884210842108421084210842108421084210842108431847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_19_21 : span 36 23 [11,13,5,7,17,19,29,31] 31 19 21 :=
  span_of (c := 0x108c210842108423185218842308c21085610cd231ac331821314221084210842108421084210842108421084210842108421044224ae1308211987420842108c210844308423184611852b0a52b18c4210842108421084210842104220210842109084210842108421084210842108c8410842108421084210821084404810842109084210842108421084210842118c630c842108421084208421084204210842108488210842108421084210846908542104210842108421084210842108421084210842108421084228c56108421084210842108421084210842108421084210842118223187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_21_23 : span 36 23 [11,13,5,7,17,19,29,31] 31 21 23 :=
  span_of (c := 0x46210c21084220842118c2148c42108421084210842108421084110440501421082208821084210842108421084230822150842108421084210842108420422108108484210842108421084210842108421084630cc42108421084210842108421084208420421090842108221084210842108421084210a5331cc6304563c44108421098c108472208c21084210842318c23084221084210842108421084210842084084210908421084210842108421084210842118442108421084210842108421084108108421210842108421084210842108421084230842318463089730ac60842608424108421084210842108421084210842108421084210842108c1304210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_23_24 : span 36 23 [11,13,5,7,17,19,29,31] 31 23 24 :=
  span_of (c := 0x2110c6208421088210844308c221084210842108421084210842108420284210842108410842108421084210842118c2210842108421084210842108421082102109084210842108421084210842108421084610ac6312d33189421084210842108421084210421081084210908421084210842108421084210853b44e10842108426098210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_24_25 : span 36 23 [11,13,5,7,17,19,29,31] 31 24 25 :=
  span_of (c := 0x308c2208c21084210842304882108421084210842108421084210842108421084210842108211042108861184211084210842108421084210842108420840848421084210842108421084210842108421184421084210842108421084210842108210212108421084210842108421084210842108461084421084210842108421084210842108210810908421082210842108421084210842108463090421088210842208821084110842084204212108421084210842108421084210842118463186318cc13042129c430942210842108421084210812108421084210842108421847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_25_26 : span 36 23 [11,13,5,7,17,19,29,31] 31 25 26 :=
  span_of (c := 0x6308463108211084318c231852308210842108421084284210841082110842104420884210421084210842108421084210a72308c6318d2b1084210842108421084210842108210810842421084210842108421084210842108463108421084210842108421082108421081090842108421084210842108421084211826398c50882138466198213047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 31 26 27 :=
  span_of (c := 0x184631108410844210084210842108421084210c10844210821886212c210884108c6218c2b08414210840428421084210842021210842084210842108421084210842108421084210842118469084610ac23208442084210842104420842108421081090842108421084210842108421084211ac1098631042631821304638846) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 31 27 28 :=
  span_of (c := 0x218c6118c42188231886358860842108421085084210842108421084201842108420842108421042208421084231842118d2308c84210842108421084210842108120421084210842108421084210842108421084210842108c635a5621084210842108421084210841084210842108421084210842108421084210842088c635c26b586410842108421084210842108421084210842108421084210842108421484631826118c239c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 31 28 29 :=
  span_of (c := 0x43108620ac626108421084210842108402108421084210c2108421082108221104110c6318c43182108428084210a10842108421084210842108421084108411084108421084210844b08c230c4842108420484090842108421024204210842108421084210842108421084210842108421084610cc34210842108421084210842108210842104210842108421084210842108421084210842108d62108421084210842108421084210841084084842108421084210842108421084210442104c62104421084110442108210842108421084210842108421084210842108421044230c2131867888c21084210842108421084210842108421084210842108421084238c26196e20987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_29_30 : span 36 23 [11,13,5,7,17,19,29,31] 31 29 30 :=
  span_of (c := 0x21084084210842108421084210842108421090846b18c630866304d2118c630ac6098c2308c108421084210842108421084210a0421084210842110821084210842108421084210842108461184631908421084210842108421084208421084108421084210842108411084208842108420884225a5288421318421084210844108421084210812042109084210842108421084208421084c2108421084410842108421081090210848421084210882108421042108462a08421088210842108421021084210842421084210842108421042108a4108423318421084210810902108421084210842109084210842108c21084210810848108421084210842108484210842108c21447) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_30_32 : span 36 23 [11,13,5,7,17,19,29,31] 31 30 32 :=
  span_of (c := 0x1084210810842108421084210842108421084242108c6318c6118c631442318c608421084210842108842108421104084210848421210811042110422084210846318c6308c215843118d64210842108421084210842108210842104210842108421084208842108421084210442108c60982410842108421084220842108421084204842108421084210442104210842108421304c7308421084211042108421084210240842121084210842108421084108421098c60882288c66312c13447) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 31 32 33 :=
  span_of (c := 0xc6308c631ac2958410842108441108421084204210842108421084842120421084210882258c610842b18c10842108421084210842108842108421088084842120421084211084210842108421084b18210844108421084210842208421108421084210842108421084211042108421084210882118c2318421085310e9230842108421084410882108822084084210848421104220841084210842108421098c631866118d6318c2308c3b1c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 31 33 34 :=
  span_of (c := 0x8cc2308421084410810842108421084210842108421210842108c60884210842208408421084210842108421090242108421084630821108421084220810842108421084210842121084210842108c630821084210844210842108408421084210842109084210842108422084430421084210844210842108420421084210842121084210842108441084230c4210ac63042108421084210842108422108421084210212108421084210842210842108410884118c631a42108421082210842108421084110842108421084210844210842108421084210842108421084208c31084630882108421084210844108421088421042042421084211042084210842108421084210845690c42108421084410882108422104204210842421084210842084210842108421084c6308421084410884108842104204210842108488210842108410842108421084463184630cd6308c2310821021084210842108421084210842108484210842b187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 31 34 36 :=
  span_of (c := 0x66108421101084210842108421084210842108424210892308421088210810842108421084210842108421210842108c2b18221084210842108408421084210842108421090842108421084631c47b18c2108c619aa10842108421084220842108422108421084210842108421084220842108421084211042318210842108421084210842108422108421084210842108422108421084210842108421084218c2308d2108c61084210842108421104210842210821084084842108441084108421084210842108421088c234842108421104221082210842084084210848422084210841084210842110421092c6318c311866398c2308c6b187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_36_37 : span 36 23 [11,13,5,7,17,19,29,31] 31 36 37 :=
  span_of (c := 0x610ec608cc210842108421084210840842108421084210908421084210842108c331442098c635ac63184611846108421084210842108421084210842108421084210842210842108421084210842108421084210c631c56108c6348c6b9864110842108421084210808421084210850842108421084204412042210846308c63108421080842108421084210842108421421084210861187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_37_38 : span 36 23 [11,13,5,7,17,19,29,31] 31 37 38 :=
  span_of (c := 0xc22108421084084210842108421084210842121084211841384c6098a1358230884131826318421044210842108421082210842108421084210842108842108421084210842108421084218c6108421084210842108421084210842108421084210842210842108421084210842108421084218421084210842108421084210842108421084210842108442108421084210842108421084210843084231841308c630cc63084618a96308c23047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 31 38 39 :=
  span_of (c := 0x6116c61884210842108421084210842108421084210842108421084230461318b2118c708c26288421084210842108421084210842108420424210848421042108421084210842108421ac231852308c6b084210842108421084210842120421084204242110842108421084210842108421084218c21084210842108421084212084210842108421084210842108421084210842108420842118c210ae211044110842088420880a1080a108420882210822108420482210821484211084210442108420280842108428421014208442108421044b08461187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_39_41 : span 36 23 [11,13,5,7,17,19,29,31] 31 39 41 :=
  span_of (c := 0x318d13042108842108421084210842108421084210842108421084210842108d1308e108421098263084210842108421084210842108421084204242108484210421084210842108421084212c6308c611842118c211846308c21184211846312421ccc7104c13044210842108421084210842108421084210842108421084210843088421084210842108421084210842108421084210842108421084230842108421084210842108421084210842108421084210842108421084730461104663184210842108421084210842108421084210212108424210821084210842108421084210c6b5c43308c2108c6108c215846108c2108c2318c23086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 31 41 42 :=
  span_of (c := 0x184708cc130851318b210c273484210842108421084210842108421081090842108481084421084210842108420cd6108421084210842088421084210842108108484210908420842108421084210842108610842108421084210842108421084210840848421090842084210842108421084210843086231846118c6318c2108c6108c630842108c61087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_42_43 : span 36 23 [11,13,5,7,17,19,29,31] 31 42 43 :=
  span_of (c := 0x1821318233042218422104c60884210842108421084210842108420421084242109084210421084210842108420ac631843108421084210842108421084210842108421024210908421042108421084210842108420a22308c6318c6108462484431084411042110421080a0284202842108822084220842108820842108463087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_43_44 : span 36 23 [11,13,5,7,17,19,29,31] 31 43 44 :=
  span_of (c := 0xc1088c631822108421084210842108421084204842108421084210842108421845229842108421084210842108421084210842108421090210842108422108420cc2108421084210842108421084210841102108421210882421082108421084210842104290842108421084210842108421084210210848424090842084210842108421084210c210842108421084210842108421084210210908481210841084210842108421084210c631ac215242108421084210842108421084210842108108484812108410842108421084210842106210886108c22104610842108823087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_44_45 : span 36 23 [11,13,5,7,17,19,29,31] 31 44 45 :=
  span_of (c := 0x108421084c60842135626108421084210842108421084210842108108421090842121084108421084210842108215842108421084210842108421084210840842121084242108210842108421084210843084210842108421084210841108421081084242108481210421084210842108421086318c2318461084621044118c2208421084611084210842108421080850842108405084210842103) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_45_47 : span 36 23 [11,13,5,7,17,19,29,31] 31 45 47 :=
  span_of (c := 0x84e708421084c109441318c6318c2108421084210842108410884210810842109104212108410842108421084210863085231846118c4310c210884108c43104210e220986609822108421084210842108421084210842108421084210842108421046608842318c210842108421084210842108421081084210908821210841084210842108421082b1cd2104421084210842108420844210840842109088212108410882108421084210843085215846118c6218c210884108c6118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_47_48 : span 36 23 [11,13,5,7,17,19,29,31] 31 47 48 :=
  span_of (c := 0x4421084210842108421084090842108421084210846088a11942210842108421084210842108421084210842108421084210842194c209ac6108563189614a4210842108421084210421084210842084424084214210821084210842108420a42b08c2108c6208c231844108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_48_49 : span 36 23 [11,13,5,7,17,19,29,31] 31 48 49 :=
  span_of (c := 0x210842108e42b042210842108421084210842102108421084242108421084211084411083884330842108421084210842108421081084210848421084842104210842108821106108421084210842108421084210210842108484210908420842108421084210d210842108421084210442108420421084210908421210841084210842108421826b0a4291842108421084210842108421084204210842121084142101210842108421084308223188631842118c2110861087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_49_51 : span 36 23 [11,13,5,7,17,19,29,31] 31 49 51 :=
  span_of (c := 0x84260842110cc131c4231ac210842108421084108842108108421084210908421210841084210842108294a529489231846118c6310c2108c6108c430e2108821304a1198421084210842108421084084210842108421090842121084108421088358c61084210842108421084110842108108421084212108424210421084210842108230a54a4a51918c2308442184220884118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_51_54 : span 36 23 [11,13,5,7,17,19,29,31] 31 51 54 :=
  span_of (c := 0x882109821108c630842318c294a54a485231846118c4310c2108c42108421084220842108421084210842108421084410441c4413042608442108421084210842042108421084210848421084210902210823185610cc630a54952621485311a46098c4308422104420ec2098c6318423184210842108421084210210842408421084212108424210821084210c6908421084210842108421084084210842108424210848421042108421084118c610842108421044108442108408421084210848421090842084210842108294a949485230a461084210842108421084210840842108421084242109084208421084210863188620842318423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_54_55 : span 36 23 [11,13,5,7,17,19,29,31] 31 54 55 :=
  span_of (c := 0x21254421084210842108421084210842108421084210842108a210842108421084210842048421084210842108421084228842108421084204210842108421084212108421084810847908421084210842042108421084210842121084210902108849084210842108408421084210842108421090842109084208424842108421084220210842108421084210842421084811084210d210842108421084204210842108421084210908421210841084212421084210842108421081084210842108421090842121084210841104908d21084210441084421084084210842108421090842121084108421084908421082108421108420421084210842120484210908120842108425242108420842210421088210421084210842211044108421210842109210842104210842108421082108421084221084210a1084108421084a52a4a484210842108421084210840902108421084210908410a101090842042490842108421084210842042108421084210848421050840484210812484210842108421084210210902108421084212108484210421104412949084210842108421084084210842108421084842121084108421084a58421090842108421080421084210842108610842108210842108210908421084210804210842108421084308421082108421084108422487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_55_57 : span 36 23 [11,13,5,7,17,19,29,31] 31 55 57 :=
  span_of (c := 0x18e511896318d611ec6b0842108420842108421084210421084210842110842108421084842104294a9614a5215a421084210842108421021084210842108421084848121084108421842110c4110461c4c2108421084210842108421084210242108421084211425304c61084210842108420421084810842108421084842121084210c21a622484210842088421084084210842108421084242108884210421084318c21085294a421084108441084210842108410844210842108821084212108421292a4442b08c210824108c23186) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_57_58 : span 36 23 [11,13,5,7,17,19,29,31] 31 57 58 :=
  span_of (c := 0x198a231c22108421084210210842108421084210842409084212108410c6318421084208442108408421084210842108421090842121084108431cc29084294a54a4ac110ac230844098422087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 31 58 59 :=
  span_of (c := 0x29c842108421021084210842108421084210908421084390842108820421084210842108421084210842422084840842108421081084210842108421084210842121104242102988421088210840842108421084210842109024220848421041484210842108420421084210842108421084242208481208210a52108411084210810842108421084210842409088212108410821084110421108421021084210842108421084842088484110840a420842108442108108421084240842108421210242421082105210421104210844108210842108421104221084210a10141082908210842108421084108421084210844110842108508420841084214a529c84210441084210842084210842108421088421084210842108a529485290e4210cc411084210844208085080842140421441084210844187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_59_61 : span 36 23 [11,13,5,7,17,19,29,31] 31 59 61 :=
  span_of (c := 0xc11084210210842108421084210842108421084842108c23184210842108408421084210842108421084814108424210831842088421084084210842108421084210842121084242108358c20842108421084110421084210842108421108421089084209294a4210a561525294a42b08c2108c610cc228ac630842108421084204210842108421084210842122084242108208c61524224a5494a5634a4290ac21084210842108408421084210842108421084842109084208610842108421084084210842108421084210842481090842084b18c61087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_61_65 : span 36 23 [11,13,5,7,17,19,29,31] 31 61 65 :=
  span_of (c := 0x18473184610a42a524210a5294a929ca4311852308c61d8c6304c614e56112928884214a92a4421088210841084210842108421084210884210842114a2490ae210842108408421084210842108421084210842421090610843b18e2318c11042210842042108421084210842108421084842109081d8521d252908429585494ac6104d21884420e2225ac61884108842108108421084210842108421084212108424210210c9690852a4a5294a5290a4210842108420421084210842108421084210908410a10114a46118c43187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_65_71 : span 36 23 [11,13,5,7,17,19,29,31] 31 65 71 :=
  span_of (c := 0xc2108108421084210842108421084210842109084610cc2952529482108421084210421084210842108822108421084910842108421082108421084210842208842108424b0a4210a52b04210842104420844108421084210884210842111292a5242b08c33084210210842108421084210842108421084242108a6108420421084210842108421084210842108484211ac29485294a3210a52944210882108421042108421084210884210842108454958a310a463084210840842108421084210842108421084210908461187) (by decide +kernel)

private theorem seed31 : checkOwnerSeed 36 31 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span31_0_5 span31_5_8) (span_append span31_8_9 (span_append span31_9_12 span31_12_13))) (span_append (span_append span31_13_15 span31_15_17) (span_append span31_17_19 (span_append span31_19_21 span31_21_23)))) (span_append (span_append (span_append span31_23_24 span31_24_25) (span_append span31_25_26 (span_append span31_26_27 span31_27_28))) (span_append (span_append span31_28_29 span31_29_30) (span_append span31_30_32 (span_append span31_32_33 span31_33_34))))) (span_append (span_append (span_append (span_append span31_34_36 span31_36_37) (span_append span31_37_38 (span_append span31_38_39 span31_39_41))) (span_append (span_append span31_41_42 span31_42_43) (span_append span31_43_44 (span_append span31_44_45 span31_45_47)))) (span_append (span_append (span_append span31_47_48 span31_48_49) (span_append span31_49_51 (span_append span31_51_54 span31_54_55))) (span_append (span_append span31_55_57 (span_append span31_57_58 span31_58_59)) (span_append span31_59_61 (span_append span31_61_65 span31_65_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_0_3 : span 36 23 [11,13,5,7,17,19,29,31] 32 0 3 :=
  span_of (c := 0x423104210210842108421084210842108481084842108463185294a22088210421084210842108421084210882210882110a9294a42a4a5108421084210841084210842108442108421084210925215292b08c6308c3b047614a92158210842108221042108421084220844210822108422148929484294a5295252918c21084204210842108421084210842108421084842118461d8c61585214a5290421082210841084210842108421108421084410929490851084210842104210842108421084421084210882214a32884210821084210842108421084210842210842124a5230a4311c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_3_6 : span 36 23 [11,13,5,7,17,19,29,31] 32 3 6 :=
  span_of (c := 0x46108d2398563085614a449984230a5420421084210821084210842108421084421084210842114ac421082108208421084210842108421084212108420842224c52308c21587630846158c295292952549485294a5290a92b1a4631042108108421084210842108421084210842421084691a76118c63185291852948d29484224a5631242910821088084210842108421084210842108424210842318423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_6_8 : span 36 23 [11,13,5,7,17,19,29,31] 32 6 8 :=
  span_of (c := 0x4211862318c2b0a521525290e54908629508421082104408421084210842108421084842104210842214ac4210842084410210842108421084210842109084210822108e6198c221042208108421084210842108421084210848421084610ac3908c611ac63186421021084210841084210842108421084421084210842210a4294a52352842042108421084210821084210884210842108421084211484294ad29888421042108108421084210842108421084242108410884631844210821084084240842108421084210842109084210842308c23187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_8_9 : span 36 23 [11,13,5,7,17,19,29,31] 32 8 9 :=
  span_of (c := 0x308423184631ac214a4214a520ca5210a5221084210820884084210842108421084210908421042110442158c421084210441081084210842108421084210908421084210844b08d4210822084084210842108421084210842109088210842308c23187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_9_10 : span 36 23 [11,13,5,7,17,19,29,31] 32 9 10 :=
  span_of (c := 0x4424842210842108421010842108421084210842809108421084108944108211084210108421084210842108501221084210821089421084210821021084210842108421084242108421084210845a10842108410840842108421084210842109084210842108421148421084108421021084210842108421084242108421084210844a10842102410840842108421084210842109084210842108421128421084084421081084210842108421084242108421084210844a108421021088420421084210842108421090842108421084211c8421084084210842104210842108422088421084210844210844a529225294a508421081088210842084210842108421108421104210842208494210842042108421084108421084210844220842108421088412508409081084210842088210842108421108421084210842210894a1084210841084204210842108421084210908421042110442112842108421042108108421090210842108421210842084421084691a842104210842108108421084210842108421210842108421084491e8421082108408421084210842108421084212108421084231a821084210840848108421084210842108484210842108921084210840842408421084210842108424210842108a12c842108421084210842042421084210842108421167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_10_12 : span 36 23 [11,13,5,7,17,19,29,31] 32 10 12 :=
  span_of (c := 0x2108c2308c6908c631ac495a5294ac290ac2b188421084210841084204210842108421084212108421084210842108442108421084108420424084210842108421090842108421084211ac6344c5188421084210842108421084210842108421084210842918721184610ac2118c614a5608c529525214a5130a46318e2304231043) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 32 12 13 :=
  span_of (c := 0x108422086219842210842108421082108108421084210842109084210842108421084215c8421084210812084204210842108421084242108421084210842108412108421084084421081084210842108421210842108421084210842884842108420421108408421084210842409084210842108421084214a842208121081088211042084210842108442108422084421084210854210842108408421084110421084210844110842108422108421084294a52a11042108421421084210821084210842210844108421084421084214a442108421084210421081204210842108421210841084210884210442a10822208421082108408421084210842109084210421104421084214a539508421084208421084084210842108421084242108421084210842160842088421042108108421084212042108424210842108421084294c8421082108421081084210842108421084842108421084210a4210842108421084210242108421084210842108421084218c210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_13_17 : span 36 23 [11,13,5,7,17,19,29,31] 32 13 17 :=
  span_of (c := 0x4210842108821108210840501420304210842108820842108c63084231846098c294a42a1084210842108420421084210821084221084210842110842108421084214a22358e2118c2884e3084269044108e421084210446118c2118c614a52a4a52944c2358c6308c118444108421084210842108421084210842108421084210842118210982128e4210886308423184631084210842108421042102108421084210848421084210842108421084630ac290a52a4892b084618ac6318c13144711c239084211846118c2118c6b18c294a52a525231862b08c4b18c130cc10987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_17_19 : span 36 23 [11,13,5,7,17,19,29,31] 32 17 19 :=
  span_of (c := 0x1082108421084611846308473185614a5294cc7308c631884210842108410842108420421084210848421084210842108421084208c2331821084e108c8210842108461184630841090842108421084210821081084210848121084210842108421084210842318c498a5124a52c108421084210842108410842042108421084842108211084210842108421126231826184c488c22084210987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_19_21 : span 36 23 [11,13,5,7,17,19,29,31] 32 19 21 :=
  span_of (c := 0x882118c21084621842118c221084210842108421084210822021084212108421084210842108421084210846198c2b0a42b48c2210844208441084210842084211040842108484210842108421084210842108422584230cc108cb3084210982108e82110c21084431842118c2318c615892210842108421084210840842108421042210842108421108421084210842108421608421088220842104421082108408421084842108210882210842108421084211846b0846318842108421084108421084204210842108484210842108421084210846b18d6188d2108421084210842108421084210842108421084210842308c13047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_21_23 : span 36 23 [11,13,5,7,17,19,29,31] 32 21 23 :=
  span_of (c := 0x10846208461084230882148c6108c63108421084210842108421084084421081084842108421084210842108421084210842b0ad6310842108421084210842108421042108108424210842108421084210842108421084231084210842108421084210842084210210842421084210842108421084208842108a61186609422088421084210842108421084210842108421084210842104421084598cc20846108472118821084210842208c219842158c2b0ac630ac6308c3098e42108420842108422084210842108421084210842108421084210842108c108421084a10987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_23_25 : span 36 23 [11,13,5,7,17,19,29,31] 32 23 25 :=
  span_of (c := 0x2308423184620842118c6108463088421084210842108421084210842084084242108421084210842108421084210842118c6188842108421084210842108421084208421024210842108421084210842108421084210856908c6118c510461104a610842108421084210842108421084210842108409084210842108e5184228842618ec2108c411842108463104210c42348c61586219a84211042108441104210822108420842042121084210842108421084210842108421084421084210842108421084210841084084210908421084210842108421084210842318c2118631c42718c21388220847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_25_26 : span 36 23 [11,13,5,7,17,19,29,31] 32 25 26 :=
  span_of (c := 0x8c210844b084610842308c221084210842108421088210842108421084210842108421042108422084210842104c21108421084210842108421084210842084204842108421084210842108421084210842108c6310842108421084210842108421084208421084210842108421084210842108421084210856098c42108421084210842108421084210421081090842108421084210842108421084210842318d31042109822308421084210842108421084210842108421084210842108421084508c21084c11187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 32 26 27 :=
  span_of (c := 0x1886208c22588430842110c6b18c6309084210842108421084210842084210821024210842108421084210842108421084210846319084210842108421084210842084210821084210842108421084210842108421084210842158c611864210842108421084210842108420842102109084210842108421084210842108421085235a2110cc10982130426308213047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 32 27 28 :=
  span_of (c := 0x420882150c6308c631882210843082108421084210842842108421042108421084210842108410842108421084210842108c2118c6319084210842108421084210842104210841084210842108421084210842108421084210842108c614cc42108442084410842108420842108421024210842108421084210842108421084230a46b0cc4108421084210842108821084210842108421084210842108421084111822308421084410842108421084210842108421084210842108421084714cc230842108421084210842108421084210842108421084210cc11187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 32 28 29 :=
  span_of (c := 0x8c6b1846309080a108421084210840210842108421086108421082108421084218c421042318c6318c6121084210842108421084210842108108421084210842108421084210842108421084210842318e63184321084210842108421084210842108410842048421084210842108421084210842108421184609424210842108421082208421084210842108421084210842108421084210842108b2104231dc2608846084e23047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_29_30 : span 36 23 [11,13,5,7,17,19,29,31] 32 29 30 :=
  span_of (c := 0x847298a608842108422084084210842108421084210848424210421042308c63184210846318c630e42308d2b184630a2221084210842108421082108421084210240908421084210842108210842108421092c6104610884210842108421084210810842108421210842108421084210821084c13084210842108421084084210842108421210842108421084110846b0842108421084210210842108421084212108421084210842108213042208c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_30_31 : span 36 23 [11,13,5,7,17,19,29,31] 32 30 31 :=
  span_of (c := 0xe2118c60982110902109021081084210842108421084212108484208410846216c735842108c629821084410842108421084221084240842108121084221084108421084210842108421088631846318c63082141084220842108822084210442084210842108421084210822108210842108421084211184109842304221084220842108421084204210842108484210842108421084110421398c109846304221587) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_31_33 : span 36 23 [11,13,5,7,17,19,29,31] 32 31 33 :=
  span_of (c := 0x3084210810842109021084210842108421084212208d2118c631821088421084210840842108421084210842109084242044108423082108421108421084210810842108421084210910124204410844108c635c421084608421084210842108421108421084210810842421090811042110422084210842108c631866108d2318c610cc2b0884210842108421084108421084220210842421084220842084210842108421084263184218cc21084410842108421081084210842108421210840908421082108421158c6b1843308c23187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 32 33 34 :=
  span_of (c := 0x42108108421084210842108421084210842109084639cc230866148c63082108421084211084210842108108421084210908421084210842110421084631cc1084210842108421084421084210842102108484210842108421088210842108421184491846b1c42b984210848108421084210842408421084210842108421084210822108421084210841108421084631842108421084210842108421084210882108421084210841084210842108421084210842131856b0842108421084410882108822084204210848421104210841084210842108421084a2918d631c422084410844110421021084210842108424210842108410842108422118e6318463088210810842108421084210842408421085042108421104210210842108421084210842108421084842108461187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_34_35 : span 36 23 [11,13,5,7,17,19,29,31] 32 34 35 :=
  span_of (c := 0x4210810842108421084210842108421084210908431084210810842108421084210842108421084242108c21084211010842108421084210842108421084842108c711846198462584631ac1084210842108421088421084210840842108484210842108421104210842108461584208421084211042110421088441084210840848421084210842110442108221084208861184631a43358c330842108421084210842108421084221042108421084210441084210842108421084210842698a9210842108421084210842210841084084212108441084210421084210842108421098c610842108441088410884210421024084210848821084220841084210842108426318c611042210422108410840842108421084210908421084208821084210884631862110842084204810842108421084210842121088210842104c2310841084084210842108421084210842108504210842118c29186) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_35_36 : span 36 23 [11,13,5,7,17,19,29,31] 32 35 36 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_36_37 : span 36 23 [11,13,5,7,17,19,29,31] 32 36 37 :=
  span_of (c := 0x18621084410210842120421084210842108421084842118c11184630421088221104210840842108421084210842122084210842108421182108421088421084210840842108421084210908421084210842108463086631ac10842108421084210844211042108420421084882108421084411084210842108415841084222042108421084211104210842108408484210842108441108421084210842108690441084210842108421084210842108842108421084210884210842108421084210842108421086358c6304c63084210842108421084210842108842104204842108441084108421084210842108421084c3158e6b08c6318c610c4421084210821021084210842120421090242108421084208426304d2318c411010842108421084210842108421084212108423487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_37_38 : span 36 23 [11,13,5,7,17,19,29,31] 32 37 38 :=
  span_of (c := 0xcc5888c631826308210882210842108421088210210842108424210842108421084210845098c31082208421084210842110842108421084210842108421084210844108842108421084210663849631826318463084114842108421104221084210842108421010850842108411084204210842108421084d330846108563186610c420887) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 32 38 39 :=
  span_of (c := 0x6188421084210210842108421084210842108484210844b184611822108221084210842108108421084210842121084210842108421084631846084210842208842108421084210840842121084210842108421084210842218c608c62248c23184210882108421084210842108421084210842108421084421084210822108421084210842108430cc21084210842108421084210842108421084210842110842042108421084210842108421084c6308421084210842108421084211082110842104420884210810902108421090210848108cc6118c6b08c610cc2118c2118461886) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_39_40 : span 36 23 [11,13,5,7,17,19,29,31] 32 39 40 :=
  span_of (c := 0x6084423182118cc1098c718422118c7b0842108421084210842108421084210842108421084211084210842108421084210842108630c46318c6318423084210842108421084421082210842028420884210441108420484210812048420842298c21084210856118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_40_41 : span 36 23 [11,13,5,7,17,19,29,31] 32 40 41 :=
  span_of (c := 0xc6731846098221084210842108421084210842108421084210842108421084210c461084210842088421084210842108421084210842108421084210842116e21942588822108421084210842108421084210840908421084211044210842108421084210c6108421084210842108421084210842108420424210842421042108421084210842108421842b18d21d8c431886308422104810884210842108421084210842108421084210842108421084210242184230844308421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 32 41 42 :=
  span_of (c := 0x3084a10844130441098210982210842108421084210842108421084204242108421090211084210842108421086158421084210842108421084210842108421081090842109084108441104210882108422085108c6b08c631886318c2108661188211a42318421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_42_43 : span 36 23 [11,13,5,7,17,19,29,31] 32 42 43 :=
  span_of (c := 0x427108c1098c3084e32884210842108421104210842108421084210842108421084210844210842182110846318c6198461084210842108421084210842108421084210242109084208421084211042210421084208421084210842108421084210842108421084090842421082108421084210842108421086318c6208c2108421084210904410844108421080a10882108441104210812108420481108442104210842110c23087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_43_44 : span 36 23 [11,13,5,7,17,19,29,31] 32 43 44 :=
  span_of (c := 0x118720842628c661084210842108421084210842108421084210842108421084210842108c610842108421084210842108421084210842108421084210842108842210609842108421084210842108421084210842108408421210848121082108421084210842108410842108421084210842108421084210840842421090242104210842108421084210843084210842108421084210842108421084204242109024210421084210842108421084218c6318421084210842108421084210842108421084084842405084108421084210842108421086318c63104430a42308c210842108461107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_44_45 : span 36 23 [11,13,5,7,17,19,29,31] 32 44 45 :=
  span_of (c := 0x6084e610425304410944631cc610842108421084210842108421084204210848422084821084210842108421084218c511842b0a46308421084210842108421084210842108408421210848420842108421084210842108631886310421184231842208462087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_45_46 : span 36 23 [11,13,5,7,17,19,29,31] 32 45 46 :=
  span_of (c := 0x231084210842108421084210842108421084210842120a60882109842108421084210842108421084210842108421084210842108421886210842108421084210842108421084210842108424084210842110842982630842108421084210842108421081084210902421084242104210842108421086998d2348c23185210842108421084210842108421084210810842421084842084210842108421084210c3318c431082108c2118c2110423127) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_46_47 : span 36 23 [11,13,5,7,17,19,29,31] 32 46 47 :=
  span_of (c := 0x9c21084d10842611626098421189210842108421084210842088421084084210908821090841084210882108421084358c294a421084210842108421084210882108420421084882105084108421084210842108430842108421084210842108421084210810842122084242104210842108121101210421084210840908421084210842108420421084842109084108421084210842108430842108421084210842108421084210210842122084842084210842108421084218c6308443084631042108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_47_49 : span 36 23 [11,13,5,7,17,19,29,31] 32 47 49 :=
  span_of (c := 0x842128421098620884210842108421084210840842108421090842108421084421084210e1118421084210842108421084210810842108421210842121042108421084210862d84210842108421084210842108420421084212108421208421084210842108420ac224852158c225866318c620842208443084610e6108846084c319821308421084210842108421084210210848109084210842108442108421108318c2108c6298421084210842108421082108442108108421208842121082108421084210842109294a46318c23108231842210c2108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_49_51 : span 36 23 [11,13,5,7,17,19,29,31] 32 49 51 :=
  span_of (c := 0x46709821104a21084210842108421084210842108421084210842108421088210a263584115cc2948d21485614866308421084210842108421084204210842108424210908410882108421084304c431842110423184218c2108442108421084210842108421084210842108409084210843398c6198221084210842108421084210210842108424210842108421108421084318c210842108421084210842108108421084210a084210908410842108421082b084230a949d29291ac6318c6110c610856308421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_51_54 : span 36 23 [11,13,5,7,17,19,29,31] 32 51 54 :=
  span_of (c := 0x18421118c63185291ad6308421129495852948c6318c210842108421084210810842108421084210908484208421084220c620886108c2a08750844230e2130ad2398d61084214a92b0a5611ac21084210842108421084210810842108421084842109084108421084420c6318421084212108421084210084210842108610842108210842108841842218423188410e2608846b985615842108421084210842108408421084210842109084210908410842108431ac61084214a4210842108420842108421084208421084421084210a02821084210842109294a5611ac63084210842108421084210840842108421084242109082108421084210823104231842318c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_54_55 : span 36 23 [11,13,5,7,17,19,29,31] 32 54 55 :=
  span_of (c := 0x2308826098c6158463084210842108221084210210842108424084242108424210421084210c31084214842108420842108421084210421084210884210842142104210842105494a52b08d63084210842108421084220210842108421084212108484208421084218c630846148442107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_55_56 : span 36 23 [11,13,5,7,17,19,29,31] 32 55 56 :=
  span_of (c := 0x1822108421084210842108421084210842108421084211245908421084210842108421084210842108421084210842114269084210842108408421084210842108421090842109084208424842108421081210210842108421084210842421084842104210a2108421084210842108108421084210842108484210908420842108490842108421084210840842108421084210848421090842088420842484210842108421084204210842108421084242108484210421084216c2108421084108842108108421084210842109084212108410842108490892112921084210421084210842108421082210842108421084210908821084a484210842104210842108420842108421088421084210842421084212921084210841084210842104210842108422110421084210908421084908e2108421084210842108421021084210848108424210908420842108428842108421084210842042108421084210842121090842084210842589410848421084210842010842108421084210c21084108421084921042208421080a21040421420280a20842208421184212462107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_56_58 : span 36 23 [11,13,5,7,17,19,29,31] 32 56 58 :=
  span_of (c := 0x8cc60885219846108421082210842102108421084210842108484220848420842109490a54a4a2291246112c2918c6318c62184210e2338842108420484210842108421084090842108421084231c43118c3b484210842108421084084210842108421084242109024210421084318463045294a4290a4608a463084210842108421084084210842108421084212120484208421086318c6318421107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 32 58 59 :=
  span_of (c := 0x1844210842108421084210842108121084210842108421ca2214862108421084410840842108421084210842109084210844210841487210842084421084084210842108421084210908421090841088148420882108842108108421084210842108424210842421042105214a521082108421084210841084210842108422108421085084108414a42104410842108421084110821084421084110842108421210829484210421084210842108421082108442108421084210842121082904429084210842108421021204210842108421084842084280848420a4210842108421084084210842108421084212108410a1012108310842108421084210810842108421084210842121084242024210d2108421084210842042108421084210842108484210908410841484210842108421081084210842108421084212108484208420a2616108409084208086010842108430084210c09084108440ae31087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_59_60 : span 36 23 [11,13,5,7,17,19,29,31] 32 59 60 :=
  span_of (c := 0x31084210842108421084204840908421084210842108421084210210842108421084210842108484210842358c2308c210842108421081084210842108421084210908821090841082918420882108842108108421084210842108421210442121082109610a5630a42084210842108421084210421084421084210842108421210529084108421084411042108420842108442108421088220842420a46112421084210842108108421084210842108421210421084212105290842108421084210210842108421084210842122084242104218c2108421084210812042108421084210842108484212108210c6312863087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_60_62 : span 36 23 [11,13,5,7,17,19,29,31] 32 60 62 :=
  span_of (c := 0x98421084084210842108421084210842108421210842318d2118c210422108420421084210842108421084210908421090840a4294a4288a5494a4490a42b9842108421084210810842108421084210842108484210908418c6298c430e262c8463084210842108408421084210842108421084844108424210430842108421084084210842108421084210842441084242104108420884210840842108421084210842108424410842421041184494a729084214a54a4e5611862108421084210840842108421084210842108488210848410c6318c41107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_62_64 : span 36 23 [11,13,5,7,17,19,29,31] 32 62 64 :=
  span_of (c := 0xc61084210210842108421084210842108421084842108d69184108842108108421084210842108421084244108421090418a4288421084210841084210842108421084211084210844834a4614a9294a4490a42b1a42108421084084210842108421084210842108484210906318c630e663484631ac33089294a521084295252958c210842108421021084210842108421084210842421082841ac6158c812108420108421084210842108430084308421083087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_64_71 : span 36 23 [11,13,5,7,17,19,29,31] 32 64 71 :=
  span_of (c := 0x184210210842108421084210842108421084212108c6308c214a5215a5214a5294a52248521525230842102108421084210842108421084210842121187630846a585294a429525290842144211042108421082108421084210884210822108451088210442104411042108421084211084110842224a9494a45318c3b1842318c298a5224a929484210a56b0a52b08c630ac3908408421084210842108421084210842108484210c421084084210842408421084210842108421210842258429185690a9490a91252529124610a26118c630842102108421084210842108421084210842421107) (by decide +kernel)

private theorem seed32 : checkOwnerSeed 36 32 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span32_0_3 span32_3_6) (span_append span32_6_8 (span_append span32_8_9 span32_9_10))) (span_append (span_append span32_10_12 (span_append span32_12_13 span32_13_17)) (span_append span32_17_19 (span_append span32_19_21 span32_21_23)))) (span_append (span_append (span_append span32_23_25 span32_25_26) (span_append span32_26_27 (span_append span32_27_28 span32_28_29))) (span_append (span_append span32_29_30 (span_append span32_30_31 span32_31_33)) (span_append span32_33_34 (span_append span32_34_35 span32_35_36))))) (span_append (span_append (span_append (span_append span32_36_37 span32_37_38) (span_append span32_38_39 (span_append span32_39_40 span32_40_41))) (span_append (span_append span32_41_42 (span_append span32_42_43 span32_43_44)) (span_append span32_44_45 (span_append span32_45_46 span32_46_47)))) (span_append (span_append (span_append span32_47_49 span32_49_51) (span_append span32_51_54 (span_append span32_54_55 span32_55_56))) (span_append (span_append span32_56_58 (span_append span32_58_59 span32_59_60)) (span_append span32_60_62 (span_append span32_62_64 span32_64_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_0_3 : span 36 23 [11,13,5,7,17,19,29,31] 33 0 3 :=
  span_of (c := 0x610840842108421084210842108421084210908421186618a56152c29125294a5294846a4a62358421184210210842108421084210842108421084212108d3b084204210842108421084210842108421084842108c6b1a5618e510842104221082108421084211044210842108841348929529294a4231252918c21084210810842108421084210842108421084210908459c8461185294a461525294a5294a5494a52118c610840842108421084210842108421084210848423183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_3_5 : span 36 23 [11,13,5,7,17,19,29,31] 33 3 5 :=
  span_of (c := 0xc321042042108421084210842108421084210908421084631a2614ac494a44944529485211221084211022084210842108421084210884210882108492888c61084234ec6108411084204210842108421084210842108481210842108c230a21084210841084210842108421084210884210842108a5290a5494a5294a52952563084630842108108421084210842108421084210842421084630842042108421084210842108421084210842421127) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_5_9 : span 36 23 [11,13,5,7,17,19,29,31] 33 5 9 :=
  span_of (c := 0x42308c6318c6b185294a9291252958529484621084210422084084210842108421084210848421084110842358c63084210ce391846318c631a8420422108420421084210842408421084242108411084211852952529125494a5294842b58522484209823b08c6318c63186114a969125294a529484624cc2210841084410240842108421084210842108484210842108d210841108421021084210842108421084210842121084224e463044211842b122290a9294a529445408421084210821084210842108421084421088210842114a92b10841084220810842108421084210842108424210842088c2104c3b08421081084210842108421084210842109084211a6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_9_10 : span 36 23 [11,13,5,7,17,19,29,31] 33 9 10 :=
  span_of (c := 0x4108c23185630cc61525294a4494ad290a92118d211cc21082210842108421084090840908421084210842108421187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_10_11 : span 36 23 [11,13,5,7,17,19,29,31] 33 10 11 :=
  span_of (c := 0x110842110821084210840421420280a1084211082208491a4421084210442021084210842108421085084210442104211c442108421082102108421084210842108424210842108421084490844210842042208840842108421084210842121084210842108421124525284210840842408421082108421084210884210842108442108422508421081088210842104210842108421108421104210884210844906840842108421084210842108210884210842108421084211084224696248842208421041108408421084210842108424210821084211084225284210842104410840842108421084210842121084208442108423108421084208821081090210842108421084242108420884210844a1084210841104210210842108421084210848421084210842108b4a508421082208421021084210842108421084242108421084211284210822084204810842108421084210842121084210842116441084210842102408421084210842108424210842108422c8421084210810902108421084210842109084210842112b10947) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_11_12 : span 36 23 [11,13,5,7,17,19,29,31] 33 11 12 :=
  span_of (c := 0xc230842118c6108461185294a42a10842108108421088210842104221082210842108421088421084494a92b0ac421084210842084210210842108421084210908421082210842108c2b18c690892108421084210842048421084210842108421084210846308421084210842108421084210842108420484210842b123) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 33 12 13 :=
  span_of (c := 0xc421084210842108421014210842108421084210841088210844210842108421080842108421084210850842108421082108421508421084210821021084210842108421084842108421084210842908442108421081088421021084210842109021210842108421084210842904242108420421088420421084210842120484210842108421084210a84090242102108421084208421084210884210842108442108421085294842a1084210840842108441082108421084211084210842108442108421ca52a11044108421042108409021084210842109084208421084421084214a8421084210841084210212042108421084212108420844210842108442108421084208421081084210842108421090842108221084210842a1084210842104210840842108421084210848421084210842108421ca729108421082108421021084210842108421084242108421084210a221da71088421084210842108420424210842108421084210e7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_13_15 : span 36 23 [11,13,5,7,17,19,29,31] 33 13 15 :=
  span_of (c := 0x110c6112421086630842348c294a5215252a10844110421084108421081084210842109084210821104421084210866318642108421084210421084084210842108421090842108421084210842158842108421082108420421084210842108421210842108421084211856088210982308ec6308c21084631c4210c4295252912842108421081084210842104210842108842108421084211084210844a10842108420421084210841084210842210842108421084421084211252b586621084210842108210842042108421084210848421084210842108421126421084210841084210210842108421084210908421084210842108d619842094c11967) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_15_17 : span 36 23 [11,13,5,7,17,19,29,31] 33 15 17 :=
  span_of (c := 0xc21108291842108c42108421084210842108404210842108508421084210821084210842118421184614a5290a8421084210842108410842102108421084242108210842110842108421089630cc621084210842108210842108108421084210848421084210842108421084635084210842108410842102108421084210842421084210842108421085634461084c1304211c84210846108c2310842108421084110842021084210842142108421042208421084210846b1ac294a5298a44948c595842318c221042108421084210210842108421084242108421084210842308c610422148421084204842108420424210842108421084211c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_17_18 : span 36 23 [11,13,5,7,17,19,29,31] 33 17 18 :=
  span_of (c := 0x210842108c3108c2318c4b1c6821084210842108408422108408421084212108421084210842108421084230852a4a8421084210842108108421084210421088421084210842110842108421084292084210842108421084108421021084210848421082108822108421084210892198c62108421084210842084210810842108421084842108421084210842108461082421084210421084210840842108421084242108421084210842108e1088e6108420847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_18_20 : span 36 23 [11,13,5,7,17,19,29,31] 33 18 20 :=
  span_of (c := 0x8423084620a4610842318d2108c234a56308c4b18c6318842108421084108421084210210902108484210842108421084210842310842108421042108421024084210842109084210842108421084210856318c6108c610842108421084210842108421084210842108421084610842108421084210842108421084210842108421085634e822084631846108421a104210842108421084210840421084214210842108420842108421084211842112464210420484210842102108421084208422108421084211084210842108421085294a42b1ac6158c6098c514422394c11847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_20_22 : span 36 23 [11,13,5,7,17,19,29,31] 33 20 22 :=
  span_of (c := 0x4410842108421188211846998c6318c2958d61488421084210842108421084208421081084212108421084210842108421084210844998c61984228884108421084210842108421084210842108421084210842108422c42131c42088c11d842108421084630846118c1090842208821084410842084084210848121084210842108421084210842108c63185294ac2a1084210842108421084210421084084210848421082110842108421082210842148e4210842108421084210842084210810842109084210842108421084210842108423210421084210842108420842108120421084242108421084210842108421084630cc210423308e1088420847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_22_25 : span 36 23 [11,13,5,7,17,19,29,31] 33 22 25 :=
  span_of (c := 0x61184410842108c6110c211846318c309852b0a8421084210842108421084210842084210212108421084210842108421084210842108c61182630cc6304410842208422088211c842308423084421cc410842318c210862098c61888421084210842108421084210441084084212108421084210842108421084210842358e608c242108421042108421084210842108421084210842108421084210842108c1084421084210842108421084210842108421084210842108421084211421304210842630e422084220844318461084230cc21086239856148c6318c630cc421084108421084210842108421084210842108421084210842108421d82308422318c12847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_25_26 : span 36 23 [11,13,5,7,17,19,29,31] 33 25 26 :=
  span_of (c := 0x2308d23084210846208c61089230cc63108421084210842108421084210241084204842108421084210842108421084210842108c6318c6310842108421084210842108421082108420424210842108421084210842108421084210a46304c108421094e208821084413167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 33 26 27 :=
  span_of (c := 0x2108421184211842210c430842118c4210842108421084210842108421082102121084210842108421084210842108421084610841112c3108c42108421084210842108421082108420421090842108421084110842108421084211ac108cc130882108421084210842108421084210842108421084210842108421084710842108421104210842108421084210842108421084210842108421082210842108421084210842108421084210842110421084210842104a308442098c3888421084210842108408484204842108421084211a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 33 27 28 :=
  span_of (c := 0x104431088221082108840210842108421084210860882108441086918c61104231042208c630421084210842108508421084208421040a108221084108421084210842108421084231846321084210842108421084210842084210421084210842108421084210842108421084210842318c6318c4210842108421084210842108420842108109084210842108421084210842108421084691084210842108421084210821084210842108421084210842108421084210842108451482318ce2118b6184c6108421987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 33 28 29 :=
  span_of (c := 0x4108441088410886308c6310c420846318421184638ac2318842108421084210821104210842108421084210842108421084210842108421084630426098c119a621084210842108421084210842108421084210842108421084210422094c13147) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_29_30 : span 36 23 [11,13,5,7,17,19,29,31] 33 29 30 :=
  span_of (c := 0x846118c608842108424084084210842108421084210848422108421082b18c631846318c6248c6318c6084210842108421084210842108502108421084210842108421084210842108421084210842308421084210902108421084210848108421084210842108421084210842108421084210842108c631ac4411084210842108220884210821084108421084210842108421044210842108421082210856b4447184c108cc20884210842108421084210210842108421210842108421084210441098e6088c11084131a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_30_31 : span 36 23 [11,13,5,7,17,19,29,31] 33 30 31 :=
  span_of (c := 0x10846118c63d022084421084810842042108421084210842121084841084110443122108421108481084210810842108421084212108484108411084108c6308c6318c6110c4b8ac2108421084240842108421084212042108421084210842108421084210842108421084210842158c6319084210842108421084210842104210821084210842108421084110842108421084208842118d6084842108421084210842084210842108421084210842108421084208421084210842130cc1304241084210842108421084210810902108484210842108421084210421084c2084d6308c1088410987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 33 31 32 :=
  span_of (c := 0x84210210842108421084210842108424084212112421184631821088421084210840842108421084210842109084221084108829842108442108821084204210842108421084212108484108211082358e2b88c630a46118c631a4631cd632108421084210842108421084208421042108421084210841104210842108441088210842131ac21104210842108421088210842108421021210842108420842108421084210842108422918c230842108421088210842108421024084210848421084210841084210842108426108421084220842108421084084210842109084410842108210842108421088c6108e210842108421084204210842108421084212108421084208421084d6308c61084231a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 33 32 33 :=
  span_of (c := 0x1084210810842108421084210842108421084212108c2108c218ac10842210842108421021084210842108421084842108822084220ec108421088422084210840842108421084210848421090220842208461d8c6918c6198210842108421084211042210842208421021090842120441084410842108421084211a46304210842108421084210842108441108421084210842208821084211042108421084210882304c6318c6944e61088210842108421084410842108421084090842110421042108421084210842108421098441084210842108422084210842108420424210842108220842108421084210842108452358c2108421084220842108421084210210842121084210842104210842108421084c288cc2118421084210842108408421084210842108424210842108221042109ac210842108421081084210842108421084212108421104210421308c11084230840842108421084210842108421084210848421187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 33 33 34 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_34_35 : span 36 23 [11,13,5,7,17,19,29,31] 33 34 35 :=
  span_of (c := 0x4210810842108421084210842108421084210908461084210810842108421084210842108421084242108c6318c6118c2104210842110442108421081084210842108421210842108421084220896104210842108422108421084210210842108421210842108421084220842118c310421084210842108421108421104210210842121084210842108422084210842118210842108421084210884210844108409021090842108421084211042108421084608421084210842208421108421084210810902421084210842108441084210842108c608421084210842108421084421084210842042421084210842108841108421084210842042108421084210842108421108421084210812108421084210842208421084210842110c2118c63084611a66110421084210842108821084211044108421084210842088210842108421084210842108446118d6318c331842208441084411042108108421084210842421084210841084210842131ac211042110441084204210842108421084212108421104210421108c2b1842318c2b127) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_35_37 : span 36 23 [11,13,5,7,17,19,29,31] 33 35 37 :=
  span_of (c := 0x1318c6318c230c42084210842210842208421021084210842108424210842108421084211ac231ac2084210842108421084421084410842042108424210842108421084210842108423182535a42318c2108422104210842108421088210842108421084210842108422084210842108422104210842108c211846318c611897318c631882110841108421042102108421084210842421084211042084210842608c8220884210821081084210842108421084242108821084208421318c6108c42084204210902108421084210842108421210842108960987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_37_38 : span 36 23 [11,13,5,7,17,19,29,31] 33 37 38 :=
  span_of (c := 0x561084210810842108421084210842108421084242108c630c6690cc2104210842110842108421081084210842108421210842108421084210896104210842108422108421088210210842108421210842108421084210848118c6118c10842108421084210842211042108421021084842108421084411084210842108420a21084210842108421084210884210842102109084210842108822108421084210842182108421084210842108421088421084210810908421084210882210842108421084210d6108c634842308c2b18c230842108422084421084210842084084210848421084210841084210842108421098c630cc6318442108421084208408421084210842108424210844208420842109ac6b0cc2118c4108108421084210842108421084210842121084230a6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 33 38 39 :=
  span_of (c := 0x21184110441318221082210842108421084084210842108424210842108421084210cc7b04c1118c6158b231ad210842108421084210842108421084210842108421084420844208842108421042210442108430cc6308421084210842108421084210842108421084210844210810842108421084810842108421098c6308c6308d2318c23084231a46110842108420214042108421084210842142108421084218c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_39_40 : span 36 23 [11,13,5,7,17,19,29,31] 33 39 40 :=
  span_of (c := 0x310842108408421084210842108421084210908421142609826118c2104c118421084210844210842108421084210810842421084210842108421084210884188c608421084210842110842108421084210842108421084210882108842108421084210728884208842108421084210442108421084210242108421210421084210842108421084210c210cc6908421084210842108421084210842108421084210842110842042108421084210842108421084c2318c6308c7358c610856158a2190842088420210842108421084280842140488411084218423587) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_40_41 : span 36 23 [11,13,5,7,17,19,29,31] 33 40 41 :=
  span_of (c := 0x188220882230a42104421084210842108421084210842108421084210842108421087609423088c630841108421084210842108421084210842108421084210904210842108421084210823124631c421084210842108421084210842108421084210842108841088411084210842084420884210c2958c6318c230842308c631842108c6308461087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 33 41 42 :=
  span_of (c := 0x56096c630c413084130865084421084210842108421084210842108421084210842108421088421084210c209441108421084210842108421084210842108421084210902210882108421084210841584210842108421084210842108421084210212108421090421084210842108421084210e6118c630842308c6308c2318c630842210442108421042210842028420214208842108420844204842184210842308c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_42_44 : span 36 23 [11,13,5,7,17,19,29,31] 33 42 44 :=
  span_of (c := 0x5130842308c630842108421084210842108421084210842108421084210842108423c4c130cc2318c231ac63084210842108421084210842108421084210242108481210421084210842108421084210d2b18c6318461188211844218c210844318821c4c1098a33086108821088421084210842108421084210842108421084210842108421084421088418c3118221084210842108421084210842108420421090842109084108441084210842108420ec21084210842108421084210842108421081090842109084108421084210842108421086b08c63184211846a1846110c63188210842112461087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_44_46 : span 36 23 [11,13,5,7,17,19,29,31] 33 44 46 :=
  span_of (c := 0x8421084210842108421021210842108421084210822108421084210842108421084210842108421084211842108421084210842108421084210842108421084210c230982308827184a6b08c610842108421084210842108421084210810848422084222084220842108421084210d4b0842958c210822318c2208c210884210882208422084210808508405084211082108441084210263088610842108c218c2108421104213c42108cc2098c2308c630ac6318c3308c230842308c211842108862087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_46_47 : span 36 23 [11,13,5,7,17,19,29,31] 33 46 47 :=
  span_of (c := 0x221084210842108421084204842108421084210842304c10842108442108421084210842108421084210842108421084210842108421088421cc1098c238842108421084210842108421084210210842421084212104210842108421084210c610842108421084210842108421084210210848421084242084410842208821084220c61085635842104442184611086118c21084211104221042108420280842842108421104221042107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_47_48 : span 36 23 [11,13,5,7,17,19,29,31] 33 47 48 :=
  span_of (c := 0xc2110821114c61084210842108421084210842108421084210842108421084210886b04c609842b0cc690ac2b18c610842108421084210842108421084210210842421084242084210842108421084218c2108421084210842108421084210840842108504212104210842108421084210c6318441484611842308421107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_48_49 : span 36 23 [11,13,5,7,17,19,29,31] 33 48 49 :=
  span_of (c := 0x4108421084c608842108421084210842108421084210842108421084210842108441c4f1318c234c4210842108421084210842108421021084212108421090821084210842108421043108421084210842108420844210840842108484210842420844108422088210843085210842108421084210841104210842108220884210842841084210842108421082b18521084210842108421084210842108408421084842104284108441104210882108210842108421084210842108421084204210842421084142084210842108421084198c6258c23184220882108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_49_51 : span 36 23 [11,13,5,7,17,19,29,31] 33 49 51 :=
  span_of (c := 0x84221042109c61318d210842108421084210842102108421084210a0844108484108421084220c3318c6198b214a96198c2108421084210842108421084210810842108504210848410842108421084218c4b18c221842208c2110421c4c21084210842108421084210842108421084210842118263047208c2238446318261d892908529084210842108421084210842108408421084822104214048421084210842108608842308c4108c221082318421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_51_52 : span 36 23 [11,13,5,7,17,19,29,31] 33 51 52 :=
  span_of (c := 0x84210842108421084210842108421084210842108c6308422084210842108421084210842108421084210842118c6b08c3108421084210842108421081084210842108428210842121082108421086b08c6118c210842108421082208822108420421084210908421084841084410842108434a52908561484210842108421084210842108108421084212108410a1042108421084210c210852318c2208c6308861087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_52_54 : span 36 23 [11,13,5,7,17,19,29,31] 33 52 54 :=
  span_of (c := 0x84210882219cc2108421084210842102108421084210842109084210844210842107635866918c294a4210842108410842108441084208421084411084210850821084210844184294e54b1856318c6110c2110842108421088210842108421084210842108421084410461107109c4109841198261084210842108421084204210842108421084842108424208421084218c6108421084210842108821084084210842108484210842420842108421108308c6144549125290842108421084210842108420421084210848420842108484210842110830ac6198d21084210842108421084204210842108421090842420842108421108318c231842308c22107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_54_55 : span 36 23 [11,13,5,7,17,19,29,31] 33 54 55 :=
  span_of (c := 0x10842210c46308421084210842108420421084210842108421210842108842108420ac21084210842108421084084210842108421090842108484108421084398521084210842104421084204210842108421090842108484108421084218461446290842108420842108441084210421084211084210842142084210842109214ac295826318c4310c2108c23087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_55_56 : span 36 23 [11,13,5,7,17,19,29,31] 33 55 56 :=
  span_of (c := 0x421084210842108421021210842108421084210842108421084210842108421084210842108421084210892104c2098c21084210842108421021084210842108421090842109042108421056298c610842108420842108442108108421084210848421084242104210842105294a5490a5294ac21084210842108421084204210842108421084842108284108421084318c210842108421084210810842108421084210848424210421084210c631846208461187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_56_57 : span 36 23 [11,13,5,7,17,19,29,31] 33 56 57 :=
  span_of (c := 0x10842108421084210840848421084210842108420c4b110842108421084210842108421084090842108421084228442108421084210840842108421084210842109084210882410842484210842108421021084210842108421084242108481210421096908421084210842108108421084210842108484210882210842108790842108421084210840842108421084210848421090242084220842484210842108421084204210842108421084242108481210421084214d2108421082208422108420421084210842408484210902420842108424842108410842108842102108421084210902421084812104211042184210842084210842108420842108421084422104210850821184210921084210422084210842108210842108422108441084284108421084a48421084108421084210842084210842108842108421084242108420e44908421084210421084210842084210842108842108421084242108421242108421082108421084110421084210844110842108421210842109210842108410842108421082108421084221084210a0210908421084a484210842108421084210210842108421084242108210a02421084092421084210842108421084084210842108421084842120284108421084908421084210842108420421084210842108424210902420842108429c421084210842108420421084210842108421090902420842108425842108421084210840842108421084210842121210821084210c52088441084210882108405010a0284050882208421084210e22087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_57_58 : span 36 23 [11,13,5,7,17,19,29,31] 33 57 58 :=
  span_of (c := 0x221084210842108421084090842102421084210842304e698442108421084204210842108421084210848121084410908218421084210842108408421084210842108421090842208484108410c4210842108421084210210842108421084210908422084841084410b610ac4918929465210a52b0842348c6208c23107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 33 58 59 :=
  span_of (c := 0x5210842108421084210840908421084210842108421842210842108420421084210842108421204242108421084390842108421081084210842108421084812108421084210a4210842108408421084210842108421090812108821090410a4210842108421084084210842108421084210908441084841084108421084210442110420421084210842108421090844108484210420e421084208442108408421084210842108421210882109082108410852948421082108421084210441084210842108442108421085082108414a529084208421084210842108421042110842108421104210848421052908521084210842108421021090210842108421090841084210908420a42108421084210842042108421084210842121082108501210841484210842108421084084210842108421084212110410a10421082908421084210842108420421084210842108421084842121042108210842108421084084210842108421084210843021210421106b5044110882108422080a1014042140501821088210842187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_59_61 : span 36 23 [11,13,5,7,17,19,29,31] 33 59 61 :=
  span_of (c := 0x26244e689ac210842108421081084210842108421084210908821084841082108d290a2610a521042108421084210842108210842210842108421084210908295252104c2b08422482430883958421084210842108421084210812108421084210842398d631846108421084108842108108421084210842108421210842109082108694896148529084108421088210842108420842110842108421104210848420a52a4842958c2108c2318c23087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_61_63 : span 36 23 [11,13,5,7,17,19,29,31] 33 61 63 :=
  span_of (c := 0x4210840842108421084210842108421084842108411084210210842108421084210842108421084842108c6108421084084210842108421084210842108484210842258c2108221084210210842108421084210842120488210842420461089290a5290a52a525210ac2b0842148d430e4210842108421084210212048421084210842108423484218ac6108410884210810842108421084210842108484210842210829882108421108420421084210842120421084242108421204434a229485294a549044210441084210842084410842108421084411084210842120a92b18c2108421084210840842108421084210842109084210848410c6098c62107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_63_68 : span 36 23 [11,13,5,7,17,19,29,31] 33 63 68 :=
  span_of (c := 0x29084204810842108421084210842108421084842112421184494a54a4a929485294a5690a9494ac63187290842308c315ac4a525290a5290ad215292958c6308421021090210842108421084210842108421210a72b1a6631842948449485614852b5221084410842108420842108421084421084220842108a5210ac2b084219072b1ac63184298844908c294852952929084295842118461c44210842042108421084210842108421084210a084211442308c614421084421081084210842108421084210842221084211072a4ab2b085294851912c6318c6318d61107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_68_71 : span 36 23 [11,13,5,7,17,19,29,31] 33 68 71 :=
  span_of (c := 0x842042108421084210842108424084210842421184210210842108421084210842108421084212108c63189490a521125214a92158210842108421082108421084210844210842108452a4a4230ac61087) (by decide +kernel)

private theorem seed33 : checkOwnerSeed 36 33 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span33_0_3 span33_3_5) (span_append span33_5_9 (span_append span33_9_10 span33_10_11))) (span_append (span_append span33_11_12 (span_append span33_12_13 span33_13_15)) (span_append span33_15_17 (span_append span33_17_18 span33_18_20)))) (span_append (span_append (span_append span33_20_22 (span_append span33_22_25 span33_25_26)) (span_append span33_26_27 (span_append span33_27_28 span33_28_29))) (span_append (span_append span33_29_30 (span_append span33_30_31 span33_31_32)) (span_append span33_32_33 (span_append span33_33_34 span33_34_35))))) (span_append (span_append (span_append (span_append span33_35_37 span33_37_38) (span_append span33_38_39 (span_append span33_39_40 span33_40_41))) (span_append (span_append span33_41_42 (span_append span33_42_44 span33_44_46)) (span_append span33_46_47 (span_append span33_47_48 span33_48_49)))) (span_append (span_append (span_append span33_49_51 (span_append span33_51_52 span33_52_54)) (span_append span33_54_55 (span_append span33_55_56 span33_56_57))) (span_append (span_append span33_57_58 (span_append span33_58_59 span33_59_61)) (span_append span33_61_63 (span_append span33_63_68 span33_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_0_3 : span 36 23 [11,13,5,7,17,19,29,31] 34 0 3 :=
  span_of (c := 0xd6318c610a52948929484494a529585290a52188c2108408421084210842108421084210842109084231a761884204210842108421084210842108421084842108c63185294a210842108420842108421084220884110842108422a4a42952529485494a52158c21084084210842108421084210842108421090842308d29d8c61449294a5110421084210421084210842110442088221084249485288a5290a529524114a4210210842108421084210842108421084212108c218842042108421084210842108421084210842421187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_3_6 : span 36 23 [11,13,5,7,17,19,29,31] 34 3 6 :=
  span_of (c := 0x1846b18c330a4614a5224a5210a52a4a54958473484615a23908c6152c298a5214a9290a92a4a5215252348663086614ec61084204210842108421084210842108421090842108463185214a529125290852952d108421084208421084210842108421084421084210845494a44b08c210842102108421084210842108421084210848409084210840842108421084210842108421084210908423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_6_8 : span 36 23 [11,13,5,7,17,19,29,31] 34 6 8 :=
  span_of (c := 0x118421da46318c214a5290a529082494a92ad8c2188c23084210842042108421084210842108421090842108420947610846318c4084221088084210842108421084210842121084210842118810842210440842108421084210842108424210842108421102108442088108421084210842108421084842108421084614a5195a9214a5294a42b0ac611866108422081084210842108421084210842108424211042b187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_8_10 : span 36 23 [11,13,5,7,17,19,29,31] 34 8 10 :=
  span_of (c := 0x842318463189630a429525224a5210a52b128421084108421081084210842108421084212108420844210842b18882108410842108108421084210842108421210842108421084231846118421084210842108409084210842108421084210842104e3908c611cc6318c610a62948842048108421084210822084210884210822108421084211089294842a4ad62108420842108408421084210842108421090842104211044235084210421084204210842108421084210842421084108842112c6118461084210842102109021084210842108421090842108423084210842042108421084210842108421090842108420987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_10_11 : span 36 23 [11,13,5,7,17,19,29,31] 34 10 11 :=
  span_of (c := 0x41084630884210842088084210842108421084210902421084210842118c3308842108108441108108421084210842108424210842108421084230a421525224a9211292318542108421042208420421084210842108421090842108421084211ac2318471042210842108421084210840908421084210842108423187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_11_12 : span 36 23 [11,13,5,7,17,19,29,31] 34 11 12 :=
  span_of (c := 0x442108442084050842101085080a10842108442088210842110821014042840421084280a1084211082208490844a208840884110808421084210842108424091084208841084421084210842081084210842108421084212108421084210842250842108210842102108421084210842108484210842108421089421084210822084084210842108421084212108421084210842112842108409044108408421084210842108424210842108421084211a84210840844110840842109021084210842421084210842108421128421084084211084084210842108421084242208421084210842112842108408421108420421084210842108424210842108421084211894b08c4210842042120421084210842084221084210842108821088421089495294210842042108441104208421084210844210842108441108421089441088104210842108420842108421084422084210842108842088942108421082088421021084210848108421210841084210884210894b48842108421044108420421090210842108421210842108421084210a84211021084210842042108421084210842121084210842108421124421084208821084084210842108421084210a084210842108422508421044108421021084210842108421084242108421084211ac4108421084210840842108421084210842421084210842112421084210842048108421084210842108484210842108449084210842108421024210842108421084210842108422084210842108421024210842108421084210842108422084210842108421084210842108421084210842108458927) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_12_13 : span 36 23 [11,13,5,7,17,19,29,31] 34 12 13 :=
  span_of (c := 0x211c43120842108421084210842108420214210842108421084210822108421084210808421084210842108428421084210841084290854210842108420842042108428084210842121084210842108421085421084210240884210210842108421084212108421084210842108429d0842108408422108408421084210842108484210842108421084210a5294a5294a52150842108408421088220841084210842108842108421084221084210a52a10842108421042108408421084210842108484210821108421084230c44210822104220842108108421084210842109084210842108421084214c842108410842108108421084210842109021210842108421084291a228885210842108421084210840908421084210842108421c47) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_13_15 : span 36 23 [11,13,5,7,17,19,29,31] 34 13 15 :=
  span_of (c := 0x84211846118c2118e60985614c429525225084220841088410842108408421084210848421082110822108421084630cc6410842208421042108420421084210842108484210842108421084210a8421084210821084210210842108421084212108421084210842108d6104470842210842108421084210842108421084210842108422084118e4211846118c2118e42108421081208421081084210842108421210842108421084210842158c2a5292a8a84210842102408421084210421084210884210842108421108421084494856318d6110842108421042108420421084210842108424210842108421084211866248a1198212c47) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_15_16 : span 36 23 [11,13,5,7,17,19,29,31] 34 15 16 :=
  span_of (c := 0x421084611046308463182121084211010844210840842108421090242108421084210842108421188421084210840842210840842108421084842108421084210842108421185614a5295a52358c6b0884210842104210842108108421084210842121084210842108421084221084210842088210840842108421084210848421084210842108423586421082108421084210210842108421084242108421084210842304c1084210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_16_18 : span 36 23 [11,13,5,7,17,19,29,31] 34 16 18 :=
  span_of (c := 0x8421084220882318423108421084210842108210840842108421084842108421084210842108421187614c84210842108421021084221081084210842421084210842108421084210846344c495252318c13088421084210421084210810902108421084212108421084210842108462c4c7098213046608e421088421084210842108421084210842108421084210842108431842118c2310842108421084210421021084210842108484210842108421084210846318c61485294a4495242318c61d0842108421042108420421084210842108424210842108421084211862904c2088230987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_18_19 : span 36 23 [11,13,5,7,17,19,29,31] 34 18 19 :=
  span_of (c := 0x8410842321042208421084221042208421084420844108421084420841584211908210842110422044210808421084210a108420882110421084210842118d33186290a96148b6308433186421084210821084210842102108421084242108421084210842108421508421084108421084210810842108421090842108421084210842118c608421084210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_19_21 : span 36 23 [11,13,5,7,17,19,29,31] 34 19 21 :=
  span_of (c := 0xc21084210842208c231842304c630a529582421084210842108421084108421081084210908421042210842108421084210843211082110421084210821084220840842108484210841108421084210842108422584630ac2884e609843098c10986310842108421184411882118c4210842108421084204821088204210842121084210842208421084210842108c62108421084210842102108842202108421090842108421084210842108421084614a9294a54210842108421084210821084410210842109084210422108421084210842108c6118c6358482108411082108421104210210842108424210842108421084210842114c6308c1318460987) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_21_24 : span 36 23 [11,13,5,7,17,19,29,31] 34 21 24 :=
  span_of (c := 0x422184210842108461184630846318c49589631856112c3304c1084210842609821084323084620842110c410846308c6158c61485291a46b8848410842108421084210421084204810842109084210842108421084210841108662108421042108421084210842108421084210842108821084210842108463048420842108421084210842108421084210842108421084210842108a1084c70984609cc3b0846208421186610846308c631ac614856158469484630cc1084c108461384210847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_24_25 : span 36 23 [11,13,5,7,17,19,29,31] 34 24 25 :=
  span_of (c := 0x421108211042108c2308c23184231c6630ad42108421084210842108421084110421081090842104221084210842108421084210846b18c421084210842108421084210822084210210908421084210842108421084210842108d3118c331462088421084210842108421084210842108421084210842108421084211421088c5184413047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_25_26 : span 36 23 [11,13,5,7,17,19,29,31] 34 25 26 :=
  span_of (c := 0xc2109042108421084210842028084210a02842108421084210861104210846318421184221084210842108421084210842104204210908421084211042108421084210842108c6118c6188c6148c821084220842110441084210421084204210908421084210842108421084210842118c208a6630476098413084210842108421084210842048421084210842108421084611c6210842108421084210812108421084210842108423447) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_26_27 : span 36 23 [11,13,5,7,17,19,29,31] 34 26 27 :=
  span_of (c := 0x11842110c23184210884210842108141088210842108805080a108421104220842108420842108c610846308c630c463084621084210842108421084210842104210842048421084210842108411084210842108421184421084210842108421084210821084210210908421084210842108421084210842108e638841088c51c42611821304c30847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_27_28 : span 36 23 [11,13,5,7,17,19,29,31] 34 27 28 :=
  span_of (c := 0x8c210846a084410842308c2308c4108c6b1ac6318c62108421084210842108421084208421084084842108421084210842108421084210842158c231c26308421084210842108421084210842108421084210842108421084210842108521084210842108421084210842108421084210842108421084210445998d2098c6108421084210842108421084210242108421084210842b8c7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_28_29 : span 36 23 [11,13,5,7,17,19,29,31] 34 28 29 :=
  span_of (c := 0x43108220896318c410846150c6318c231ac6318c2318c22108421084210842108421042108421084210842108421084210842108421084210846b184230c221084210842108421084210842108421084210842108421084210842108e6148421084210842108421084210842108421084210842108421084211c23118a1088c33847) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_29_30 : span 36 23 [11,13,5,7,17,19,29,31] 34 29 30 :=
  span_of (c := 0x118441184731846318c211846104463084630c26198c6210842108421084210842108421042108420484210842108420884210842108421044211884210842108421084210842084210842108421084210842104420842108421084210846421084210842108421044208421084210842108421084210442104210842108421084c108426390421084210842108421084210240842121084210842108421084110421098c2108421084210842108421021084210842421084210842108421042108c4210842108421084210810842108421090842108421084210822084c108422108421084210810842108421084210848420484210842108c530a43b047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_30_31 : span 36 23 [11,13,5,7,17,19,29,31] 34 30 31 :=
  span_of (c := 0x118c6308c6118c621842108c1084210842108421108421084240810842109084421084210842084410842108d6318c4308d6318c6118c2304842108211082210841104210842108421084210842108411084208421084210842109826088c631cc134441318469182210842042108421084210842108421084842108423047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_31_32 : span 36 23 [11,13,5,7,17,19,29,31] 34 31 32 :=
  span_of (c := 0x108c6b0a61108421084410810842108421084210842420484222084208431042108842108821084084210842108421084212108842108221084b042110822108821084210210842108421084212108882108221082118c2108423082108421084210844210842108821021084212108844088211042110421084210a2108421084210842108842108441084084210908444108411084108821084210846318c6108e2108421082208842108421084210442108421084210842108421084210842108421084210842308c33085331c46b184218a663984210842108421084204210842108421084242108421084208421084c6188c210842108420484084210842108421084212108422084210462308c2b587) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_32_33 : span 36 23 [11,13,5,7,17,19,29,31] 34 32 33 :=
  span_of (c := 0x108420421084210842108421084210842108424230846108421084204210842108421084210842108424210888318d619846884210844211042108420421084210842108424210888210422104219821084210844110842108420421084240842109084222042108841088231842108c1084210842108421084421084220842042108484211084208442084410842108421442108421084211042108842108421084084212108444108211082108421084210846318c630842108421084110842108421084208842108421084210842108421084210842108421084210846318c210842102441084210842108422084210842108421084210842108821084210842108441084210856918c33089630846318c61d85611ac2348c33587) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_33_34 : span 36 23 [11,13,5,7,17,19,29,31] 34 33 34 :=
  span_of (c := 0x10842042108421204210842108421084210842423084210810842108421084210842108421084212102c211842108421088084210842108421084210842109084211046398c63082108422108421084210810842108421084210908821104410844108c630421084210842210842108420421084210842121084220882108821104230842108c10842108421084211042210842108421021084842108821084210844108421084210a210842108421084210842210842208421021090842110441084410882108421084211ae7318423184610842108441084210842108422084210842108421084210842108821084210842108441084210846308c61088210842108421084410842108421084210842108421042108421084210842108421084461108421084210842108210842108422081084842108441084108421084210842108421358c2118c6318522084210842108421021084210842108421210842108411042108426158463084210842102108421084210842108421084242208421084611852208108421084210842108421084210842121084231a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_34_36 : span 36 23 [11,13,5,7,17,19,29,31] 34 34 36 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_36_37 : span 36 23 [11,13,5,7,17,19,29,31] 34 36 37 :=
  span_of (c := 0x30a421084204212042108421084210842108421090842312c2308c63082108421104421084410810842108421084210908421084210842208c68842108421108421084210810842108421084244108421084210882108c231ac619a620842108421084210842108442208421084204242108421084210884210442084421084248c2308421084208842108421084210442108441084210842110842108421084210842108421084210c6118c6318c6318c210842108421084210842210841084204212108441084210421084210842108421084d6988c6b18d61184420844210821084084210842140421084242108441084208421092c3308c69984210810842108421084210842108421084212108421586) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_37_38 : span 36 23 [11,13,5,7,17,19,29,31] 34 37 38 :=
  span_of (c := 0x615cc711846b0c410842108842108421084084210842108421084842108421084210842884210842210842108421021084210842108424210842108421084210e210842108442108421084204210842108421090842108421084210842308c6084210842108421108421088210810842109024210842108421084210842210c6318c20842108421084210842108444108421084204242108421084210884210842108421084308c230a42108420884210842108421044210842108421084210884210842108421084210842108421084308d2108422084210842108421104210842108421084210842108441084210842108422084210842108c6318c6b18d2a8c46958c6308d498cc2158c1108408421084210842108421084210842108484210a7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_38_39 : span 36 23 [11,13,5,7,17,19,29,31] 34 38 39 :=
  span_of (c := 0xc2a884211042042108421084210842108421084212108422584611856104210882210842108421021084210842108421210842108421084210ac6118c6358c311846118c6318c3b58c71084210842108421084210884210421081090842110421082108421084210842108421318c21084210842108421088421084108108421210882108421042108421084210842114842108422084421084110842084084210850441084210841084210842108421096c2108422084421044220442084084210842109084210842108210842108421098c6158c211084208842104204210842108421084210908422084210821084c4210842108410810842108421084210842121084210842104212d8c6918c63087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_39_40 : span 36 23 [11,13,5,7,17,19,29,31] 34 39 40 :=
  span_of (c := 0x10842108108421084210842108421084210908421084210842042108421084210842120421084842108771085609a66308210882210842108421084210210842108424210842108421084210844b18210842110842108421084210842042109024210842108421084210842108c60884228421084210842108442108421084210842108421084210842208442108421084210843d8c6318c6108421084210842108421084210842108421084210842210842088221084110842104411084208d3308c6108c6108c614846108c331cc6118421c87) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_40_41 : span 36 23 [11,13,5,7,17,19,29,31] 34 40 41 :=
  span_of (c := 0x30842108420421084210842108421084210848421084210842108408421084210842108421084212108421142608c46318410882210842108421084210210842108421210842108421084210842ac4411842108421084221084210842108421084084242108421084220842210842108421a66308e2148c610ac1318c63184610842108421084211084210842108084284210842108421021084210848108422b0446308c421084211042108221010842108421085082208842104420421084c21088421104210822021084210842108421420884210441108109892110842104420210842108421084214042142104421044118463086) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_41_42 : span 36 23 [11,13,5,7,17,19,29,31] 34 41 42 :=
  span_of (c := 0x18882108421084210840908121084210842108421087110842108421084210842048421084210842108421084210843098e11584130ce110842108421084210842108421084210842108421084210842108421084410841118420884210842108421084210842108421084210842108442108421084210842108421a4210842108421084210842108421084210212108421084821084210844108841084210d630ac2318c21084210842108421084210842108421084210842208842108421084210842108421084210c631a4231842318d210842108c6118421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_42_43 : span 36 23 [11,13,5,7,17,19,29,31] 34 42 43 :=
  span_of (c := 0x108842108421084210812108421084210842108421084630423104c6084e608ce6098d1108421084210842108421084210842108420424210842111042108421084210842108421846318c2304c210842108421084210842108421084210842048421110421084210842108421084211043084210842108421084210842108421084210212108882108421084210842108421084218c631842118823184220846308421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_43_44 : span 36 23 [11,13,5,7,17,19,29,31] 34 43 44 :=
  span_of (c := 0x630842108421084210842108421084210842108421084631846104c3108421084210842108421084210842108421084210842108421084210a421084210842108421084210842108421084210842108421084210844b08c6304c63084210842108421084210842108421084210212108421208821084210842108421084210d2118d611842108421084210842108421084210842108421084212028210842108421084210842108430ac6b18c410842110421088441084210844208405084210884108421084210884108121084110c211842158421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_44_45 : span 36 23 [11,13,5,7,17,19,29,31] 34 44 45 :=
  span_of (c := 0xc108423108421084210842108421084210842108421084210842108c130cc6084211d822108d21084210842108421084210842108421021090842110442108421084210842108421076b58c61084210842108421084210842108421084210812108411110841088210842108442084410d631866b0846208463184210842118c23087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_45_46 : span 36 23 [11,13,5,7,17,19,29,31] 34 45 46 :=
  span_of (c := 0x884210842108421084210812108421084210842108e1088221084210842108421084210842108421084210842108421186608c22098c130842118421084210842108421084210842108420421210844108842108421084210842108420ac6108421084210842108421084208842108408484211042220842108421084210842108431852318c210842108421084210842108421084210810848441088821084210842108421084210c335842218423188210842108441187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_46_48 : span 36 23 [11,13,5,7,17,19,29,31] 34 46 48 :=
  span_of (c := 0x30942608c411982210842108421084210842108421084210842108421084210842110862d84131866308b230896248c6318c630c92108c21188211042210842108841080a1080a1010a1104210842108821883b042608421084221c4c1184d730842108421084210842108421084210210842421104211104210842108421084210c21084210842108421084210842108420421090844108444108421084210842108420842108421084210842108421084210842042121088210848210842108441088410842164611452918c6b18c6210421104221842208463087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_48_49 : span 36 23 [11,13,5,7,17,19,29,31] 34 48 49 :=
  span_of (c := 0xc221084210842108421084210842108421084210842114210842108cb234426308423084210842108421084210842108421021084242108421108421084230842108421052108421084210842108420884210840842109084210844420442108421084210843045614a421084210842108421084210842108420421084842104410908421084210842108430ac130842108421084210842108421084084210842121088821084210842108420426308863084421842108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_49_51 : span 36 23 [11,13,5,7,17,19,29,31] 34 49 51 :=
  span_of (c := 0x4221084210842108421084210842108421084210842114210982108443908421084210842108421081084210842121084210842108842108421222318c63184691242b0a4630c42108421084210842108421084084210842109084222084210842108421026198c430842208462084410e2108421088421084210842108421084210842108421084210842108421846608421308421084210842108421084204210842108424220842111042108421084418c2108c21084210842108421084210842108108421090882108442108421088210842108325c5294a46318d231a423184221082108421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_51_53 : span 36 23 [11,13,5,7,17,19,29,31] 34 51 53 :=
  span_of (c := 0x1084210844618c4135846318d61484210842108421042208421084210821084421084210882821084210842208290a44a5846358c6318c6108441088620863108422084210842108421084210842108421084210ac2104c6358c61084210842108421084210840842108421090842108421090211088210d635ac2108c210842108421084110421108421021084210888421044421084210842108420a9494a52918c6318c610886108c6308421087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_53_54 : span 36 23 [11,13,5,7,17,19,29,31] 34 53 54 :=
  span_of (c := 0x44210842108421084210812108421084210842108470844108442108421084210842108421084210842108421084210842208c108a421084210842108421084084210842108421090842108444108421084258421084210842108421084204210842108421210842108882108421084218c21084295a5294ac2318c21084210842108421084210810842408421084842108882108421084220c61584411042218c21107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_54_55 : span 36 23 [11,13,5,7,17,19,29,31] 34 54 55 :=
  span_of (c := 0x230842631ce331842108421084210842108408421084210842109084210844410842108434ac61084214842108421082108421104210841084210844210842108428090882108414842108421082108421084210821084210884210842108504210842108424a9294a461084210842108421084210840902108421084242108410a08421084204263185630846308463108841088210842108404284050842108841088210861087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_55_57 : span 36 23 [11,13,5,7,17,19,29,31] 34 55 57 :=
  span_of (c := 0x108442298c631842108421084210842042108421084210842121084212088210842184635862108429525294c52358c21084210842108421084084210842108421084842120882108421083318a2118c2110c61c422108421084210842108421084210842108421084211842304263184210842108421084204210842108421084212108421088821084218421084210842108421084084210842108421090842108444108421088318c61084214e9494a52918c63084210842108421084210210842108421084212108444108421084208c6108c4108c61487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_57_58 : span 36 23 [11,13,5,7,17,19,29,31] 34 57 58 :=
  span_of (c := 0x4421084210842108421081210842108421084210845888421084210842108421084210842108421084210842108b21084210842108421084210842108421084210842108423884210842108420421084210842108421210842108421084510842108421084204210842108421084212108421084210884908421084210840842108421084210848109084210882220842c44210842108421084210210842108421084210908421084441084210a210842108421084210810842108481084210908421084441088410849084210842108421084084210842140421084842108822208421084248421084210442108420421084210842108424210844111084108821242108421082110842102108421084210842121084210848210842109211242248421084108421084210841108420884210844108421084242108420a94a52b21044210842108421084210810842108421084210908422042821084210921084210842108421084084210842108421084242110444108421084b484210842108421081084210842108421084212108882108421092108421084210842042108421084210842109090441088210859104492084210844108420280a028084210c11042108441086a1084210842108421084202142108421084210842107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_58_59 : span 36 23 [11,13,5,7,17,19,29,31] 34 58 59 :=
  span_of (c := 0x6108a211084210842108408421084210842108424210842108421084214a4210842108421084084210842108421084212108422084821084104d290c529084210422084210842108210842108421108422084210a08421082948421082108421084210841084210842108842108421085042108414a419084210842084210842108410842108421088421084210842421084188529484210842108421084210210842108421084210908412042821084208421084210842108421021084210842108421090844108282108420a421084210842108420421084210842108424210882111042108414e621084210842108120421084210842108421091044410842104295104211042108405010a028085014202842110421088218421187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_59_61 : span 36 23 [11,13,5,7,17,19,29,31] 34 59 61 :=
  span_of (c := 0x231084210842108421084210842048421084210842108e68886230a421084208842108408421084210842108421090842108442108435a5214c9494a52108410842108421104210842084211044210842108422084842124290ac610842108421084210810842108421084210842121084211104210c631ac6318c210e62b9cc2308c6108421084210842108108421084210842108424211042110842108690842108221084210210842108421084210848422084221084210c610a56a52529124290a529184210842108421084204210842108421090210908821082821084318c2108421084210812042108421084210842108504222084210c6258c21087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_61_64 : span 36 23 [11,13,5,7,17,19,29,31] 34 61 64 :=
  span_of (c := 0x18621084204210842108421084210842108421091042114d490826308d6b08529c452948210842108421084210841084210844210842108421084212489210821084410842104210842108421084211084220842108456088c6148421084210210842108421084210842108421210844418d631831088421084204210842108421084210842109084210846108c6b18c111a5294a4210822a589494a461084210842108408421084210842108421084244108410a08609866308841d82131846118c2344c218ac294a52088522585215ac6318c42087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_64_69 : span 36 23 [11,13,5,7,17,19,29,31] 34 64 69 :=
  span_of (c := 0x318422582494ac224a529484210a5615292888c6318763484634ac29524694a549084215a21084210842108420842108421084421084210842114422084410821084210842108421084210844220842614a52908421084084210842108421084210842108421210846358c61d862108420421084210842108421084210842109084211a62308c614856a485294a529489230892948c631ac3b0cc61184610a42a5a429525294a4490a42958462589630e2210840842108421084210842108421084210a08421d842318c615841084220842108410842108421084210842208842108421258511484210ad614a72b08d6198c63087) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_69_71 : span 36 23 [11,13,5,7,17,19,29,31] 34 69 71 :=
  span_of (c := 0x44210210842108421084210842108421084212108c210810842108421084210842108421084210908463085224a520925214a54944210842108410842108421084210884210842108a522489225852108420421084210842108421084210842108424231a7) (by decide +kernel)

private theorem seed34 : checkOwnerSeed 36 34 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span34_0_3 span34_3_6) (span_append span34_6_8 (span_append span34_8_10 span34_10_11))) (span_append (span_append span34_11_12 (span_append span34_12_13 span34_13_15)) (span_append span34_15_16 (span_append span34_16_18 span34_18_19)))) (span_append (span_append (span_append span34_19_21 (span_append span34_21_24 span34_24_25)) (span_append span34_25_26 (span_append span34_26_27 span34_27_28))) (span_append (span_append span34_28_29 (span_append span34_29_30 span34_30_31)) (span_append span34_31_32 (span_append span34_32_33 span34_33_34))))) (span_append (span_append (span_append (span_append span34_34_36 (span_append span34_36_37 span34_37_38)) (span_append span34_38_39 (span_append span34_39_40 span34_40_41))) (span_append (span_append span34_41_42 (span_append span34_42_43 span34_43_44)) (span_append span34_44_45 (span_append span34_45_46 span34_46_48)))) (span_append (span_append (span_append span34_48_49 (span_append span34_49_51 span34_51_53)) (span_append span34_53_54 (span_append span34_54_55 span34_55_57))) (span_append (span_append span34_57_58 (span_append span34_58_59 span34_59_61)) (span_append span34_61_64 (span_append span34_64_69 span34_69_71))))))

end A325480Modular.AnchorCertificate

open A325480Modular.AnchorCertificate

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by
  intro i hi lo
  interval_cases i
  exacts [seed25, seed26, seed27, seed28, seed29, seed30, seed31, seed32, seed33, seed34]
