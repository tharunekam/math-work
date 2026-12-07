import OccurrenceEmbedding
import PermutationCoding
import RankMarking

namespace OeisA271648.Marked

open Scanner Coding

/-- Fix the two surplus flags at every time in the nondeterministic scanner. -/
def fixedAccept (rf cf : ℕ → Bool) (t : ℕ) (s : Mark) (odd : Bool) : List Letter → Prop
  | [] => s = finalMark ∧ odd = false
  | e :: es => ∃ dest, advance s odd e (rf t) (cf t) = some dest ∧
      fixedAccept rf cf (t+1) dest (!odd) es

private theorem fixed_congr {rf cf rg cg : ℕ → Bool} (es : List Letter)
    (t : ℕ) (s : Mark) (odd : Bool)
    (hr : ∀ j, t ≤ j → rf j = rg j) (hc : ∀ j, t ≤ j → cf j = cg j) :
    fixedAccept rf cf t s odd es → fixedAccept rg cg t s odd es := by
  induction es generalizing t s odd with
  | nil => exact id
  | cons e es ih =>
    rintro ⟨d,hs,ht⟩
    refine ⟨d, ?_, ?_⟩
    · simpa only [← hr t (le_refl t), ← hc t (le_refl t)] using hs
    · apply ih (t+1) d (!odd) _ _ ht
      · intro j hj; exact hr j (by omega)
      · intro j hj; exact hc j (by omega)

theorem accepts_iff_flags (es : List Letter) (t : ℕ) (s : Mark) (odd : Bool) :
    acceptsFrom s odd es ↔ ∃ rf cf : ℕ → Bool, fixedAccept rf cf t s odd es := by
  induction es generalizing t s odd with
  | nil =>
    constructor
    · intro h; exact ⟨fun _ => false, fun _ => false, h⟩
    · rintro ⟨_, _, h⟩; exact h
  | cons e es ih =>
    constructor
    · rintro ⟨er,ec,d,hm,ht⟩
      obtain ⟨r,c,tail⟩ := (ih (t+1) d (!odd)).mp ht
      let r' := fun j : ℕ => if j=t then er else r j
      let c' := fun j : ℕ => if j=t then ec else c j
      refine ⟨r',c',d,?_,?_⟩
      · simpa [r',c'] using hm
      · apply fixed_congr es (t+1) d (!odd) _ _ tail
        · intro j hj; simp [r',show j ≠ t by omega]
        · intro j hj; simp [c',show j ≠ t by omega]
    · rintro ⟨r,c,d,hm,ht⟩
      exact ⟨r t,c t,d,hm,(ih (t+1) d (!odd)).mpr ⟨r,c,ht⟩⟩

/-- Retained tags are zero based; a surplus endpoint has no tag. -/
def tag (f : ℕ → Bool) (i : ℕ) : Option ℕ :=
  if f i then none else some (retainedIdx f i)

def partnerTag (f : ℕ → Bool) (i : ℕ) : Option ℕ :=
  (tag f i).map pairPatternRank

def compatible (rf cf : ℕ → Bool) (r c : ℕ) : Prop :=
  partnerTag rf r = tag cf c

instance (rf cf : ℕ → Bool) (r c : ℕ) : Decidable (compatible rf cf r c) := by
  unfold compatible; infer_instance

theorem compatible_symm {rf cf : ℕ → Bool} {r c : ℕ} :
    compatible rf cf r c ↔ compatible cf rf c r := by
  unfold compatible partnerTag
  cases h : tag rf r <;> cases k : tag cf c <;> simp [pairPatternRank_involutive]
  rename_i a b
  constructor <;> intro hh
  · subst b; simp [pairPatternRank_involutive]
  · subst a; simp [pairPatternRank_involutive]

/-- Express a zero-based absolute rank as the scanner's one-based demand minus time. -/
def shifted (t : ℕ) (d : Option ℕ) : Demand :=
  d.map fun i => (i : ℤ) + 1 - (t : ℤ)

theorem shifted_injective (t : ℕ) : Function.Injective (shifted t) := by
  intro a b
  cases a <;> cases b <;> simp [shifted] <;> omega

theorem lower_shifted (t : ℕ) (d : Option ℕ) :
    lower (shifted t d) = shifted (t+1) d := by
  cases d <;> simp [lower,shifted] <;> omega

def oddAt (t : ℕ) : Bool := t % 2 == 0

theorem oddAt_next (t : ℕ) : oddAt (t+1) = !(oddAt t) := by
  unfold oddAt
  by_cases h : t%2=0
  · have h' : (t+1)%2=1 := by omega
    simp [h,h']
  · have ht : t%2=1 := by omega
    have h' : (t+1)%2=0 := by omega
    simp [ht,h']

/-- The marking at a cut is determined by the actual open endpoint lists. -/
def markFrame (rf cf : ℕ → Bool) (t : ℕ) (s : Frame) : Mark :=
  ⟨extrasBefore rf t, extrasBefore cf t,
   s.rows.map (fun i => shifted t (partnerTag rf i)),
   s.cols.map (fun j => shifted t (partnerTag cf j))⟩

def HostMarks {N : ℕ} (π : Equiv.Perm (Fin N)) (rf cf : ℕ → Bool) : Prop :=
  extrasBefore rf N = 3 ∧ extrasBefore cf N = 3 ∧
    ∀ i : Fin N, compatible rf cf i.val (π i).val

theorem matched_iff_hostMarks {n : ℕ} (π : Equiv.Perm (Fin (2*n+3))) :
    MatchedEmbeddings n π ↔ ∃ rf cf : ℕ → Bool, HostMarks π rf cf := by
  constructor
  · rintro ⟨r,c,hr,hc,hm⟩
    refine ⟨embExtras r, embExtras c, (by rw [extrasBefore_embExtras hr]; omega),
      (by rw [extrasBefore_embExtras hc]; omega), ?_⟩
    intro i
    by_cases hi : ∃ j, r j = i
    · obtain ⟨j,rfl⟩ := hi
      simp [compatible,partnerTag,tag,hm,retainedIdx_embExtras hr,retainedIdx_embExtras hc]
    · have hrx : embExtras r i.val = true := by
        cases ht : embExtras r i.val with
        | true => rfl
        | false =>
          obtain ⟨j,hj⟩ := (embExtras_false_iff r i.isLt).mp ht
          exact (hi ⟨j, Fin.ext hj⟩).elim
      have hcx : embExtras c (π i).val = true := by
        cases ht : embExtras c (π i).val with
        | true => rfl
        | false =>
          obtain ⟨j,hj⟩ := (embExtras_false_iff c (π i).isLt).mp ht
          have he : c j = π i := Fin.ext hj
          have hh : π (r (pairSwap j)) = π i := by simpa [he] using hm (pairSwap j)
          exact (hi ⟨pairSwap j,π.injective hh⟩).elim
      simp [compatible,partnerTag,tag,hrx,hcx]
  · rintro ⟨rf,cf,hrb,hcb,hcompat⟩
    obtain ⟨r,hr,_,rRank,rCov⟩ := exists_embedding_of_marking (k:=2*n) rf (by omega)
      (show extrasBefore rf (2*n+3) = (2*n+3)-(2*n) by omega)
    obtain ⟨c,hc,_,cRank,cCov⟩ := exists_embedding_of_marking (k:=2*n) cf (by omega)
      (show extrasBefore cf (2*n+3) = (2*n+3)-(2*n) by omega)
    refine ⟨r,c,hr,hc,?_⟩
    intro j
    have rf0 := (rCov (r j)).mpr ⟨j,rfl⟩
    have he := hcompat (r j)
    have cf0 : cf (π (r j)).val = false := by
      cases hx : cf (π (r j)).val <;> simp_all [compatible,partnerTag,tag]
    obtain ⟨k,hk⟩ := (cCov (π (r j))).mp cf0
    have hkval : pairPatternRank j.val = k.val := by
      rw [← hk] at he cf0
      simpa [compatible,partnerTag,tag,rf0,cf0,rRank,cRank] using he
    have hswap : pairSwap j = k := Fin.ext hkval
    simpa [hswap] using hk.symm

theorem rank_at_time (f : ℕ → Bool) (t : ℕ) :
    rank (f t) (extrasBefore f t) = shifted (t+1) (tag f t) := by
  have hb := extrasBefore_le f t
  cases h : f t <;> simp [rank,shifted,tag,h,retainedIdx] <;> omega

theorem demand_at_time (f : ℕ → Bool) (t : ℕ) :
    demand (f t) (oddAt t) (extrasBefore f t) = shifted (t+1) (partnerTag f t) := by
  have hb := extrasBefore_le f t
  cases h : f t with
  | true => simp [demand,shifted,partnerTag,tag,h]
  | false =>
    let u := extrasBefore f t
    have hu : u ≤ t := hb
    have ht : t%2=0 ∨ t%2=1 := by omega
    have hg : u%2=0 ∨ u%2=1 := by omega
    change demand false (oddAt t) u = shifted (t+1) (partnerTag f t)
    rcases ht with ht|ht <;> rcases hg with hg|hg <;>
      simp [demand,shifted,partnerTag,tag,h,oddAt,retainedIdx,pairPatternRank,ht,hg,← show extrasBefore f t = u from rfl] <;> omega

private def selectedPass (f : ℕ → Demand) (w : Demand) : Option ℕ → Bool
  | none => true
  | some x => f x == w

private theorem eraseIdx_map' {α β : Type} (f : α → β) (xs : List α) (k : ℕ) :
    (xs.map f).eraseIdx k = (xs.eraseIdx k).map f := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [List.eraseIdx_cons_succ, ih]

private theorem consume_aligned (f : ℕ → Demand) (w : Demand) {xs ys : List ℕ}
    {i : Option (Fin 4)} {r : Option ℕ} (hs : takeChoice i xs = some (r,ys)) :
    consume (xs.map f) i w =
      (if selectedPass f w r then some (ys.map f) else none) := by
  cases i with
  | none =>
    simp only [takeChoice,Option.some.injEq,Prod.mk.injEq] at hs
    rcases hs with ⟨rfl,rfl⟩
    rfl
  | some k =>
    cases h : xs[k.val]? with
    | none => simp [takeChoice,takeAt_eq,h] at hs
    | some a =>
      simp only [takeChoice,takeAt_eq,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hs
      rcases hs with ⟨rfl,rfl⟩
      simp [consume,selectedPass,List.getElem?_map,h,eraseIdx_map']

private theorem selected_shape {xs ys : List ℕ} {i : Option (Fin 4)} {r : Option ℕ}
    (hs : takeChoice i xs = some (r,ys)) : i.isNone = r.isNone := by
  cases i with
  | none =>
    simp only [takeChoice,Option.some.injEq,Prod.mk.injEq] at hs
    rcases hs with ⟨rfl,rfl⟩; rfl
  | some k =>
    cases h : takeAt k.val xs with
    | none => simp [takeChoice,h] at hs
    | some a =>
      rcases a with ⟨z,zs⟩
      simp only [takeChoice,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hs
      rcases hs with ⟨rfl,rfl⟩; rfl

private theorem lowering (f : ℕ → Bool) (t : ℕ) (xs : List ℕ) :
    (xs.map (fun i => shifted t (partnerTag f i))).map lower =
      xs.map (fun i => shifted (t+1) (partnerTag f i)) := by
  simp [List.map_map,Function.comp_def,lower_shifted]

private theorem newRank (f : ℕ → Bool) (t : ℕ) :
    shifted (t+1) (tag f t) = rank (f t) (extrasBefore f t) :=
  (rank_at_time f t).symm

theorem fresh_from_partner {rf cf : ℕ → Bool} {r c t : ℕ}
    (hg : compatible rf cf r c) (hc : t ≤ c) :
    fresh (extrasBefore cf t) (shifted t (partnerTag rf r)) = true := by
  rw [show partnerTag rf r = tag cf c from hg]
  cases hx : cf c with
  | true => simp [tag,hx,shifted,fresh]
  | false =>
    rw [show tag cf c = some (retainedIdx cf c) by simp [tag,hx]]
    change decide (-(extrasBefore cf t : ℤ) < (retainedIdx cf c : ℤ) + 1 - (t : ℤ)) = true
    exact decide_eq_true (retainedIdx_fresh cf hc)

def GoodEdges (rf cf : ℕ → Bool) (s : Frame) : Prop :=
  ∀ r c, (r,c) ∈ s.edges → compatible rf cf r c

def GoodOpen (rf cf : ℕ → Bool) (t : ℕ) (s : Frame) : Prop :=
  extrasBefore rf t ≤ 3 ∧ extrasBefore cf t ≤ 3 ∧ s.rows.length ≤ 4 ∧
    (markFrame rf cf t s).rows.all (fresh (extrasBefore cf t)) = true ∧
    (markFrame rf cf t s).cols.all (fresh (extrasBefore rf t)) = true

/-- Apply the scanner's budget, retained-rank demand and width tests to an
aligned endpoint frame, after checking the newly closed edges. -/
private def emit (rf cf : ℕ → Bool) (t : ℕ) (s : Frame) (ok : Bool) : Option Mark :=
  let m := markFrame rf cf t s
  if 3 < m.usedRows || 3 < m.usedCols then none else
  if ok then
    if m.rows.length ≤ 4 && m.rows.all (fresh m.usedCols) && m.cols.all (fresh m.usedRows)
    then some m else none
  else none

private theorem emit_eq_some {rf cf : ℕ → Bool} {t : ℕ} {s : Frame} {ok : Bool} {d : Mark} :
    emit rf cf t s ok = some d ↔ ok = true ∧ GoodOpen rf cf t s ∧ d = markFrame rf cf t s := by
  let m := markFrame rf cf t s
  let overBudget : Bool := decide (3 < m.usedRows) || decide (3 < m.usedCols)
  let valid : Bool := decide (m.rows.length ≤ 4) && m.rows.all (fresh m.usedCols) &&
    m.cols.all (fresh m.usedRows)
  have hg : GoodOpen rf cf t s ↔ overBudget = false ∧ valid = true := by
    simp [GoodOpen, overBudget, valid, m, markFrame] <;> tauto
  rw [hg]
  change (if overBudget then none else if ok then if valid then some m else none else none) =
    some d ↔ ok = true ∧ (overBudget = false ∧ valid = true) ∧ d = m
  cases overBudget <;> cases ok <;> cases valid <;> simp <;> exact eq_comm

private def shiftedPass (t : ℕ) (d e : Option ℕ) : Bool := shifted t d == shifted t e

private theorem shiftedPass_true {t : ℕ} {d e : Option ℕ} :
    shiftedPass t d e = true ↔ d = e := by
  simp only [shiftedPass,beq_iff_eq]
  exact ⟨fun he => shifted_injective t he, congrArg (shifted t)⟩

private theorem self_emit (rf cf : ℕ → Bool) (t : ℕ) (s : Frame) :
    advance (markFrame rf cf t s) (oddAt t) none (rf t) (cf t) =
    emit rf cf (t+1) ⟨s.rows,s.cols,(t,t)::s.edges⟩
      (shiftedPass (t+1) (partnerTag rf t) (tag cf t)) := by
  by_cases br : 3 < extrasBefore rf t + (rf t).toNat
  · simp [advance,emit,markFrame,extrasBefore_succ,br]
  by_cases bc : 3 < extrasBefore cf t + (cf t).toNat
  · simp [advance,emit,markFrame,extrasBefore_succ,br,bc]
  by_cases eq : shifted (t+1) (partnerTag rf t) = shifted (t+1) (tag cf t)
  all_goals simp [advance,emit,markFrame,lowering,rank_at_time,demand_at_time,
    extrasBefore_succ,shiftedPass,Function.comp_def,lower_shifted,br,bc,eq]

private theorem keep_map (f : ℕ → Demand) (xs : List ℕ) (choice : Option ℕ) (t : ℕ) :
    (keepFresh xs choice t).map f = (if choice.isNone then xs.map f ++ [f t] else xs.map f) := by
  cases choice <;> simp [keepFresh]

private theorem pair_emit (rf cf : ℕ → Bool) (t : ℕ) (s : Frame)
    {i j : Option (Fin 4)} {r c : Option ℕ} {rr cc : List ℕ}
    (hir : takeChoice i s.rows = some (r,rr)) (hjc : takeChoice j s.cols = some (c,cc)) :
    advance (markFrame rf cf t s) (oddAt t) (some (i,j)) (rf t) (cf t) =
    emit rf cf (t+1) (pairFrame s t r c rr cc)
      (selectedPass (fun x => shifted (t+1) (partnerTag rf x)) (shifted (t+1) (tag cf t)) r &&
       selectedPass (fun x => shifted (t+1) (partnerTag cf x)) (shifted (t+1) (tag rf t)) c) := by
  have hi := consume_aligned (fun x => shifted (t+1) (partnerTag rf x)) (shifted (t+1) (tag cf t)) hir
  have hj := consume_aligned (fun x => shifted (t+1) (partnerTag cf x)) (shifted (t+1) (tag rf t)) hjc
  have ish := selected_shape hir
  have jsh := selected_shape hjc
  by_cases br : 3 < extrasBefore rf t + (rf t).toNat
  · simp [advance,emit,markFrame,extrasBefore_succ,br]
  by_cases bc : 3 < extrasBefore cf t + (cf t).toNat
  · simp [advance,emit,markFrame,extrasBefore_succ,br,bc]
  cases tr : selectedPass (fun x => shifted (t+1) (partnerTag rf x)) (shifted (t+1) (tag cf t)) r <;>
    cases tc : selectedPass (fun x => shifted (t+1) (partnerTag cf x)) (shifted (t+1) (tag rf t)) c <;>
    simp [advance,emit,markFrame,lowering,rank_at_time,demand_at_time,extrasBefore_succ,
      Function.comp_def,lower_shifted,hi,hj,pairFrame,keep_map,ish,jsh,tr,tc,br,bc]

private theorem selectedPass_row {rf cf : ℕ → Bool} {t : ℕ} {r : Option ℕ} :
    selectedPass (fun x => shifted (t+1) (partnerTag rf x)) (shifted (t+1) (tag cf t)) r = true ↔
      ∀ x ∈ r.toList, compatible rf cf x t := by
  cases r with
  | none => simp [selectedPass]
  | some x =>
    simp only [selectedPass,beq_iff_eq,Option.toList_some,List.mem_singleton,forall_eq]
    exact ⟨fun he => shifted_injective (t+1) he, fun he => congrArg (shifted (t+1)) he⟩

private theorem pair_edges {rf cf : ℕ → Bool} {t : ℕ} {s : Frame} {r c : Option ℕ} {rr cc : List ℕ}
    (hs : GoodEdges rf cf s) :
    GoodEdges rf cf (pairFrame s t r c rr cc) ↔
      (∀ x ∈ r.toList, compatible rf cf x t) ∧ (∀ y ∈ c.toList, compatible cf rf y t) := by
  constructor
  · intro h
    constructor
    · intro x hx
      apply h x t
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    · intro y hy
      apply compatible_symm.mp
      apply h t y
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
  · rintro ⟨hr,hc⟩ x y he
    change (x,y) ∈ newEdges r c t ++ s.edges at he
    rcases List.mem_append.mp he with hn|ho
    · rcases List.mem_append.mp hn with h|h
      · obtain ⟨j,hj,hxy⟩ := List.mem_map.mp h
        cases hxy
        exact hr _ hj
      · obtain ⟨j,hj,hxy⟩ := List.mem_map.mp h
        cases hxy
        exact compatible_symm.mpr (hc _ hj)
    · exact hs x y ho

/-- A successful step filters precisely by the newly formed edge checks and by
the scanner's explicit prefix safeguards. -/
theorem aligned_step {rf cf : ℕ → Bool} {t : ℕ} {s u : Frame} {e : Letter} {d : Mark}
    (hs : GoodEdges rf cf s) (hu : rawStep s t e = some u) :
    advance (markFrame rf cf t s) (oddAt t) e (rf t) (cf t) = some d ↔
      GoodEdges rf cf u ∧ GoodOpen rf cf (t+1) u ∧ d = markFrame rf cf (t+1) u := by
  cases e with
  | none =>
    simp only [rawStep,Option.some.injEq] at hu
    subst u
    rw [self_emit,emit_eq_some,shiftedPass_true]
    have eq : GoodEdges rf cf ⟨s.rows,s.cols,(t,t)::s.edges⟩ ↔ compatible rf cf t t := by
      constructor
      · intro h; exact h t t (by simp)
      · intro h x y hx
        rcases List.mem_cons.mp hx with hxy|hold
        · cases hxy; exact h
        · exact hs _ _ hold
    rw [eq]
    rfl
  | some ij =>
    obtain ⟨i,j⟩ := ij
    cases hr : takeChoice i s.rows with
    | none => simp [rawStep,hr] at hu
    | some row =>
      obtain ⟨r,rr⟩ := row
      cases hc : takeChoice j s.cols with
      | none => simp [rawStep,hr,hc] at hu
      | some col =>
        obtain ⟨c,cc⟩ := col
        simp [rawStep,hr,hc] at hu
        subst u
        rw [pair_emit rf cf t s hr hc,emit_eq_some,Bool.and_eq_true,selectedPass_row,
          selectedPass_row,pair_edges hs]

end OeisA271648.Marked
