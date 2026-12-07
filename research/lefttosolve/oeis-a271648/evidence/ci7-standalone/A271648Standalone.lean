import Mathlib

namespace OeisA271648

/-- The zero-based value of `21 ⊕ ⋯ ⊕ 21` at position `i`. -/
def pairPatternRank (i : ℕ) : ℕ := 2 * (i / 2) + (1 - i % 2)

/-- The selected positions give a subsequence with the relative order of
`n` consecutive decreasing pairs, each smaller than every later pair. -/
def ContainsPairs (n : ℕ) (π : Equiv.Perm (Fin (2 * n + 3))) : Prop :=
  ∃ e : Fin (2 * n) → Fin (2 * n + 3), StrictMono e ∧
    ∀ i j, π (e i) < π (e j) ↔ pairPatternRank i.val < pairPatternRank j.val

/-- Count the host permutations themselves. Multiple embeddings contribute once. -/
noncomputable def countHosts (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n + 3)) =>
    ContainsPairs n π).card

/-- Shar's conjecture, with the rational polynomial cleared of its denominator 3. -/
def SourceConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    3 * countHosts n =
      32 * n ^ 6 + 96 * n ^ 5 + 80 * n ^ 4 + 16 * n ^ 3 +
      38 * n ^ 2 + 59 * n + 39

end OeisA271648

/- Source module Scanner. -/

namespace OeisA271648.Scanner

/-- None connects the new row and column. In a pair of choices the first chooses
an earlier row for the new column, the second an earlier column for the new
row. An absent choice leaves the corresponding new endpoint open. -/
abbrev Letter := Option (Option (Fin 4) × Option (Fin 4))

/-- A retained endpoint stores its required opposite rank minus the current time.
A surplus endpoint has demand none. -/
abbrev Demand := Option ℤ

structure Mark where
  usedRows : Nat
  usedCols : Nat
  rows : List Demand
  cols : List Demand
  deriving DecidableEq, Repr, Inhabited

def start : Mark := ⟨0, 0, [], []⟩

def rank (extra : Bool) (used : Nat) : Demand :=
  if extra then none else some (-(used : ℤ))

def demand (extra odd : Bool) (used : Nat) : Demand :=
  if extra then none else
    some (-(used : ℤ) + if odd != (used % 2 == 1) then 1 else -1)

def lower (x : Demand) : Demand := x.map fun d => d - 1

def fresh (usedOpposite : Nat) (x : Demand) : Bool :=
  match x with
  | none => true
  | some d => decide (-(usedOpposite : ℤ) < d)

def consume (xs : List Demand) (i : Option (Fin 4)) (partner : Demand) :
    Option (List Demand) :=
  match i with
  | none => some xs
  | some k => if xs[k.val]? == some partner then some (xs.eraseIdx k.val) else none

/-- Advance one diagonal cut with guessed surplus status for the new row and
column. The odd flag gives the parity of the new time, starting with true. -/
def advance (s : Mark) (odd : Bool) (e : Letter) (extraRow extraCol : Bool) :
    Option Mark := do
  let nr := s.usedRows + extraRow.toNat
  let nc := s.usedCols + extraCol.toNat
  if 3 < nr || 3 < nc then none else
    let rows := s.rows.map lower
    let cols := s.cols.map lower
    let rowRank := rank extraRow s.usedRows
    let colRank := rank extraCol s.usedCols
    let rd := demand extraRow odd s.usedRows
    let cd := demand extraCol odd s.usedCols
    let (rr, cc) ← match e with
      | none => if rd == colRank then some (rows, cols) else none
      | some (i, j) => do
        let xr ← consume rows i colRank
        let xc ← consume cols j rowRank
        pure (if j.isNone then xr ++ [rd] else xr,
              if i.isNone then xc ++ [cd] else xc)
    if rr.length ≤ 4 && rr.all (fresh nc) && cc.all (fresh nr) then
      some ⟨nr, nc, rr, cc⟩
    else none

def finalMark : Mark := ⟨3, 3, [], []⟩

/-- The nondeterministic choice of surplus points witnesses pattern containment. -/
def acceptsFrom (s : Mark) (nextOdd : Bool) : List Letter → Prop
  | [] => s = finalMark ∧ nextOdd = false
  | e :: es => ∃ er ec : Bool, ∃ dest : Mark,
      advance s nextOdd e er ec = some dest ∧ acceptsFrom dest (!nextOdd) es

def Recognized (word : List Letter) : Prop := acceptsFrom start true word

/-- Count uncolored words, irrespective of the number of successful markings. -/
noncomputable def countWords (N : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun word : Fin N → Letter => Recognized (List.ofFn word)).card

end OeisA271648.Scanner

/- Source module PermutationCoding. -/

namespace OeisA271648.Coding

open Scanner

/-- Select an exposed endpoint, preserving the order of the others. -/
def takeAt {α : Type*} : ℕ → List α → Option (α × List α)
  | 0, x :: xs => some (x, xs)
  | _+1, [] => none
  | 0, [] => none
  | k+1, x :: xs => (takeAt k xs).map fun p => (p.1, x :: p.2)

theorem takeAt_eq {α : Type*} (xs : List α) (i : ℕ) :
    takeAt i xs = (xs[i]?).map (fun x => (x, xs.eraseIdx i)) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [takeAt, ih, List.getElem?_cons_succ, List.eraseIdx_cons_succ]
      cases xs[i]? <;> rfl

theorem perm_takeAt {α : Type*} {xs ys : List α} {i : ℕ} {x : α}
    (hr : takeAt i xs = some (x,ys)) : (x::ys).Perm xs := by
  induction xs generalizing i ys with
  | nil => cases i <;> simp [takeAt] at hr
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [takeAt, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      exact .refl _
    | succ i =>
      cases h : takeAt i as with
      | none => simp [takeAt,h] at hr
      | some p =>
        obtain ⟨b,bs⟩ := p
        simp only [takeAt,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        exact (List.Perm.swap _ _ _).trans ((ih h).cons _)

/-- Each endpoint is either matched to the earlier selected point or remains open. -/
def takeChoice {α : Type*} (i : Option (Fin 4)) (xs : List α) :
    Option (Option α × List α) :=
  match i with
  | none => some (none,xs)
  | some k => (takeAt k.val xs).map fun p => (some p.1,p.2)

theorem perm_takeChoice {α : Type*} {xs ys : List α} {i : Option (Fin 4)} {q : Option α}
    (hr : takeChoice i xs = some (q,ys)) : (q.toList ++ ys).Perm xs := by
  cases i with
  | none =>
    simp only [takeChoice, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact .refl _
  | some k =>
    cases h : takeAt k.val xs with
    | none => simp [takeChoice,h] at hr
    | some p =>
      obtain ⟨x,xs'⟩ := p
      simp only [takeChoice,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      exact perm_takeAt h

structure Frame where
  rows : List ℕ
  cols : List ℕ
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr

def empty : Frame := ⟨[], [], []⟩

def RowSlots (s : Frame) := s.rows ++ s.edges.map Prod.fst
def ColSlots (s : Frame) := s.cols ++ s.edges.map Prod.snd

def Valid (t : ℕ) (s : Frame) : Prop :=
  (RowSlots s).Perm (List.range t) ∧ (ColSlots s).Perm (List.range t)

theorem valid_empty : Valid 0 empty := ⟨.refl _, .refl _⟩

def keepFresh (xs : List ℕ) (partner : Option ℕ) (t : ℕ) :=
  if partner.isNone then xs ++ [t] else xs

def newEdges (r c : Option ℕ) (t : ℕ) : List (ℕ × ℕ) :=
  (r.toList.map fun old => (old,t)) ++ (c.toList.map fun old => (t,old))

def pairFrame (s : Frame) (t : ℕ) (r c : Option ℕ) (rr cc : List ℕ) : Frame :=
  ⟨keepFresh rr c t, keepFresh cc r t, newEdges r c t ++ s.edges⟩

/-- Uncolored step. The bound is checked separately to expose the pure matching step. -/
def rawStep (s : Frame) (t : ℕ) (e : Letter) : Option Frame :=
  match e with
  | none => some ⟨s.rows, s.cols, (t,t) :: s.edges⟩
  | some (i,j) => do
    let (r,rr) ← takeChoice i s.rows
    let (c,cc) ← takeChoice j s.cols
    pure (pairFrame s t r c rr cc)

def step (s : Frame) (t : ℕ) (e : Letter) : Option Frame := do
  let out ← rawStep s t e
  if out.rows.length ≤ 4 ∧ out.cols.length ≤ 4 then some out else none

def run (s : Frame) (t : ℕ) : List Letter → Option Frame
  | [] => some s
  | e::es => (step s t e).bind fun out => run out (t+1) es

/-- A closed bounded event word determines this specific list of row-column edges. -/
def Complete (word : List Letter) (edges : List (ℕ × ℕ)) : Prop :=
  run empty 0 word = some ⟨[], [], edges⟩

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

def openRows {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val < t ∧ t ≤ (π i).val

def openCols {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  openRows π.symm t

def WidthFour {N : ℕ} (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ t : ℕ, (openRows π t).card ≤ 4 ∧ (openCols π t).card ≤ 4

def Encodes {N : ℕ} (π : Equiv.Perm (Fin N)) (word : List Letter) : Prop :=
  word.length = N ∧ ∃ edges, Complete word edges ∧
    ∀ i : Fin N, (i.val, (π i).val) ∈ edges

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

private theorem slide {α : Type*} (xs : List α) (a : α) (tail : List α) :
    (xs ++ a :: tail).Perm (a :: (xs ++ tail)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (ih.cons x).trans (.swap _ _ _)

private theorem slideTwo {α : Type*} (xs : List α) (a b : α) (tail : List α) :
    (xs ++ a :: b :: tail).Perm (a :: b :: (xs ++ tail)) :=
  (slide xs a (b::tail)).trans ((slide xs b tail).cons a)

private theorem range_next (t : ℕ) : (t :: List.range t).Perm (List.range (t+1)) := by
  simpa [List.range_succ] using (slide (List.range t) t []).symm

private theorem rows_pair (s : Frame) (t : ℕ) (r c : Option ℕ) (rr cc : List ℕ) :
    (RowSlots (pairFrame s t r c rr cc)).Perm
      (t :: ((r.toList ++ rr) ++ s.edges.map Prod.fst)) := by
  cases r with
  | none =>
    cases c <;> simpa [RowSlots,pairFrame,keepFresh,newEdges,List.append_assoc]
      using slide rr t (s.edges.map Prod.fst)
  | some x =>
    cases c with
    | none => simpa [RowSlots,pairFrame,keepFresh,newEdges,List.append_assoc]
        using slideTwo rr t x (s.edges.map Prod.fst)
    | some y => simpa [RowSlots,pairFrame,keepFresh,newEdges,List.append_assoc]
        using (slideTwo rr x t (s.edges.map Prod.fst)).trans (.swap _ _ _)

private theorem cols_pair (s : Frame) (t : ℕ) (r c : Option ℕ) (rr cc : List ℕ) :
    (ColSlots (pairFrame s t r c rr cc)).Perm
      (t :: ((c.toList ++ cc) ++ s.edges.map Prod.snd)) := by
  cases c with
  | none =>
    cases r <;> simpa [ColSlots,pairFrame,keepFresh,newEdges,List.append_assoc]
      using slide cc t (s.edges.map Prod.snd)
  | some y =>
    cases r <;> simpa [ColSlots,pairFrame,keepFresh,newEdges,List.append_assoc]
      using slideTwo cc t y (s.edges.map Prod.snd)

theorem rawStep_valid {s u : Frame} {t : ℕ} {e : Letter} (hs : Valid t s)
    (he : rawStep s t e = some u) : Valid (t+1) u := by
  rcases hs with ⟨hrows,hcols⟩
  cases e with
  | none =>
    simp only [rawStep, Option.some.injEq] at he
    subst u
    exact ⟨(slide s.rows t (s.edges.map Prod.fst)).trans
      ((hrows.cons t).trans (range_next t)),
      (slide s.cols t (s.edges.map Prod.snd)).trans ((hcols.cons t).trans (range_next t))⟩
  | some ij =>
    obtain ⟨i,j⟩ := ij
    cases hr : takeChoice i s.rows with
    | none => simp [rawStep,hr] at he
    | some row =>
      obtain ⟨r,rr⟩ := row
      cases hc : takeChoice j s.cols with
      | none => simp [rawStep,hr,hc] at he
      | some col =>
        obtain ⟨c,cc⟩ := col
        simp [rawStep,hr,hc] at he
        subst u
        have h1 := (perm_takeChoice hr).append_right (s.edges.map Prod.fst)
        have h2 := (perm_takeChoice hc).append_right (s.edges.map Prod.snd)
        exact ⟨(rows_pair s t r c rr cc).trans
          (((h1.trans hrows).cons t).trans (range_next t)),
          (cols_pair s t r c rr cc).trans
          (((h2.trans hcols).cons t).trans (range_next t))⟩

theorem step_valid {s u : Frame} {t : ℕ} {e : Letter} (hs : Valid t s)
    (he : step s t e = some u) : Valid (t+1) u := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at he
  | some v =>
    by_cases hw : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,hw] at he
      subst u
      exact rawStep_valid hs hr
    · simp [step,hr,hw] at he

theorem run_valid {word : List Letter} {s u : Frame} {t : ℕ} (hs : Valid t s)
    (he : run s t word = some u) : Valid (t+word.length) u := by
  induction word generalizing s t with
  | nil =>
    simp [run] at he
    subst u
    simpa using hs
  | cons e es ih =>
    cases ht : step s t e with
    | none => simp [run,ht] at he
    | some v =>
      simp [run,ht] at he
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (step_valid hs ht) he

theorem complete_projections {word : List Letter} {edges : List (ℕ × ℕ)}
    (hw : Complete word edges) :
    (edges.map Prod.fst).Perm (List.range word.length) ∧
      (edges.map Prod.snd).Perm (List.range word.length) := by
  simpa [Valid,RowSlots,ColSlots] using run_valid valid_empty hw

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

theorem eq_of_nodup_projection {α β : Type*} (f : α → β) {xs : List α}
    (hs : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (he : f a = f b) :
    a = b := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    have hh := List.nodup_cons.mp hs
    rcases List.mem_cons.mp ha with hac | haTail
    · subst c
      rcases List.mem_cons.mp hb with hba | hbTail
      · exact hba.symm
      · exact False.elim (hh.1 (List.mem_map.mpr ⟨b,hbTail,he.symm⟩))
    · rcases List.mem_cons.mp hb with hbc | hbTail
      · subst c
        exact False.elim (hh.1 (List.mem_map.mpr ⟨a,haTail,he⟩))
      · exact ih hh.2 haTail hbTail

theorem edges_unique_host {N : ℕ} {edges : List (ℕ × ℕ)}
    (hr : (edges.map Prod.fst).Perm (List.range N))
    (hc : (edges.map Prod.snd).Perm (List.range N)) :
    ∃! π : Equiv.Perm (Fin N), ∀ i : Fin N, (i.val, (π i).val) ∈ edges := by
  classical
  have hrn : (edges.map Prod.fst).Nodup := hr.nodup_iff.mpr List.nodup_range
  have hcn : (edges.map Prod.snd).Nodup := hc.nodup_iff.mpr List.nodup_range
  have rows : ∀ i : Fin N, ∃ j : Fin N, (i.val,j.val) ∈ edges := by
    intro i
    obtain ⟨⟨a,b⟩, hab, heq⟩ := List.mem_map.mp (hr.mem_iff.mpr (List.mem_range.mpr i.isLt))
    change a = i.val at heq
    subst a
    have hb : b ∈ edges.map Prod.snd := List.mem_map.mpr ⟨_, hab, rfl⟩
    exact ⟨⟨b,List.mem_range.mp (hc.mem_iff.mp hb)⟩,hab⟩
  have cols : ∀ j : Fin N, ∃ i : Fin N, (i.val,j.val) ∈ edges := by
    intro j
    obtain ⟨⟨a,b⟩, hab, heq⟩ := List.mem_map.mp (hc.mem_iff.mpr (List.mem_range.mpr j.isLt))
    change b = j.val at heq
    subst b
    have ha : a ∈ edges.map Prod.fst := List.mem_map.mpr ⟨_,hab,rfl⟩
    exact ⟨⟨a,List.mem_range.mp (hr.mem_iff.mp ha)⟩,hab⟩
  choose f hf using rows
  have hinj : Function.Injective f := by
    intro a b h
    have eqpair := eq_of_nodup_projection Prod.snd hcn (hf a) (hf b) (congrArg Fin.val h)
    exact Fin.ext (congrArg Prod.fst eqpair)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a,hab⟩ := cols b
    have eqpair := eq_of_nodup_projection Prod.fst hrn (hf a) hab rfl
    exact ⟨a,Fin.ext (congrArg Prod.snd eqpair)⟩
  let π := Equiv.ofBijective f ⟨hinj,hsurj⟩
  refine ⟨π, hf, ?_⟩
  intro σ hσ
  apply Equiv.ext
  intro i
  exact Fin.ext (congrArg Prod.snd (eq_of_nodup_projection Prod.fst hrn (hσ i) (hf i) rfl))

theorem complete_unique_permutation {N : ℕ} {word : List Letter} {edges : List (ℕ × ℕ)}
    (hlen : word.length = N) (hw : Complete word edges) :
    ∃! π : Equiv.Perm (Fin N), Encodes π word := by
  obtain ⟨hr,hc⟩ := complete_projections hw
  rw [hlen] at hr hc
  obtain ⟨π,hπ,huniq⟩ := edges_unique_host hr hc
  refine ⟨π, ⟨hlen,edges,hw,hπ⟩, ?_⟩
  rintro σ ⟨_, other, ho, hσ⟩
  have heq : edges = other := by
    have hout := Option.some.inj (hw.symm.trans ho)
    exact congrArg Frame.edges hout
  subst other
  exact huniq σ hσ

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

def Graph {N : ℕ} (π : Equiv.Perm (Fin N)) (r c : ℕ) : Prop :=
  ∃ i : Fin N, i.val = r ∧ (π i).val = c

def PrefixOf {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) (s : Frame) : Prop :=
  Valid t s ∧ ∀ r c, (r,c) ∈ s.edges ↔ r < t ∧ c < t ∧ Graph π r c

theorem prefix_empty {N : ℕ} (π : Equiv.Perm (Fin N)) : PrefixOf π 0 empty := by
  refine ⟨valid_empty, ?_⟩
  simp [empty]

theorem graph_col_unique {N : ℕ} {π : Equiv.Perm (Fin N)} {r c d : ℕ}
    (hc : Graph π r c) (hd : Graph π r d) : c = d := by
  obtain ⟨i,hi,hic⟩ := hc
  obtain ⟨j,hj,hjd⟩ := hd
  have h : i=j := Fin.ext (hi.trans hj.symm)
  subst j
  exact hic.symm.trans hjd

theorem graph_row_unique {N : ℕ} {π : Equiv.Perm (Fin N)} {r s c : ℕ}
    (hr : Graph π r c) (hs : Graph π s c) : r = s := by
  obtain ⟨i,hi,hic⟩ := hr
  obtain ⟨j,hj,hjc⟩ := hs
  have h : i=j := π.injective (Fin.ext (hic.trans hjc.symm))
  subst j
  exact hi.symm.trans hj

private theorem no_repeat_across {α : Type*} {xs ys : List α}
    (hn : (xs++ys).Nodup) {r : α} (h : r ∈ xs) : r ∉ ys := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp h with rfl | h
    · intro hy
      exact hh.1 (List.mem_append_right _ hy)
    · exact ih hh.2 h

theorem open_row_iff {N : ℕ} {π : Equiv.Perm (Fin N)} {t : ℕ} {s : Frame}
    (hc : PrefixOf π t s) (i : Fin N) : i.val ∈ s.rows ↔ i ∈ openRows π t := by
  have hr := hc.1.1
  have hv : (RowSlots s).Nodup := hr.nodup_iff.mpr List.nodup_range
  constructor
  · intro hi
    have hit : i.val < t := List.mem_range.mp
      (hr.mem_iff.mp (List.mem_append_left _ hi))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hit,?_⟩
    by_contra! hlt
    have hh := (hc.2 i.val (π i).val).mpr ⟨hit,hlt,i,rfl,rfl⟩
    exact no_repeat_across hv hi (List.mem_map.mpr ⟨_,hh,rfl⟩)
  · intro hi
    obtain ⟨_, ht, hv⟩ := Finset.mem_filter.mp hi
    rcases List.mem_append.mp (hr.mem_iff.mpr (List.mem_range.mpr ht)) with h | h
    · exact h
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp h
      obtain ⟨r,c⟩ := p
      change r = i.val at he
      subst r
      obtain ⟨_,hl,hg⟩ := (hc.2 _ _).mp hp
      have heq := graph_col_unique hg (show Graph π i.val (π i).val from ⟨i,rfl,rfl⟩)
      omega

theorem open_col_iff {N : ℕ} {π : Equiv.Perm (Fin N)} {t : ℕ} {s : Frame}
    (hc : PrefixOf π t s) (j : Fin N) : j.val ∈ s.cols ↔ j ∈ openCols π t := by
  have ht := hc.1.2
  have hv : (ColSlots s).Nodup := ht.nodup_iff.mpr List.nodup_range
  constructor
  · intro hj
    have hjt : j.val < t := List.mem_range.mp
      (ht.mem_iff.mp (List.mem_append_left _ hj))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hjt,?_⟩
    by_contra! hlt
    have hg : Graph π (π.symm j).val j.val := ⟨π.symm j,rfl,by simp⟩
    have hh := (hc.2 _ _).mpr ⟨hlt,hjt,hg⟩
    exact no_repeat_across hv hj (List.mem_map.mpr ⟨_,hh,rfl⟩)
  · intro hj
    obtain ⟨_, hlt, hfront⟩ := Finset.mem_filter.mp hj
    rcases List.mem_append.mp (ht.mem_iff.mpr (List.mem_range.mpr hlt)) with h | h
    · exact h
    · obtain ⟨⟨r,c⟩,hp,he⟩ := List.mem_map.mp h
      change c = j.val at he
      subst c
      obtain ⟨hl,_,hg⟩ := (hc.2 _ _).mp hp
      have heq := graph_row_unique hg (show Graph π (π.symm j).val j.val from
        ⟨π.symm j,rfl,by simp⟩)
      omega

theorem takeAt_of_mem {α : Type*} {a : α} {xs : List α} (ha : a ∈ xs) :
    ∃ i < xs.length, ∃ ys, takeAt i xs = some (a,ys) := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨0, by simp, bs, rfl⟩
    · obtain ⟨i,hi,ys,hy⟩ := ih ha
      refine ⟨i+1,by simpa using hi,b::ys,?_⟩
      simp [takeAt,hy]

theorem bounded_choice_of_mem {a : ℕ} {xs : List ℕ} (hw : xs.length ≤ 4) (ha : a ∈ xs) :
    ∃ i : Fin 4, ∃ ys, takeChoice (some i) xs = some (some a,ys) := by
  obtain ⟨k,hk,ys,hys⟩ := takeAt_of_mem ha
  exact ⟨⟨k,lt_of_lt_of_le hk hw⟩,ys,by simp [takeChoice,hys]⟩

end OeisA271648.Coding

/- Source module PermutationPrefix. -/

namespace OeisA271648.Coding

open Scanner

theorem run_append (s : Frame) (t : ℕ) (xs ys : List Letter) :
    run s t (xs++ys) = (run s t xs).bind fun u => run u (t+xs.length) ys := by
  induction xs generalizing s t with
  | nil => simp [run]
  | cons e es ih =>
    cases hh : step s t e with
    | none => simp [run,hh]
    | some v =>
      simpa [run,hh,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih v (t+1)

private def EdgeGrowth (t : ℕ) (s u : Frame) : Prop :=
  (∀ p ∈ s.edges, p ∈ u.edges) ∧
  (∀ p ∈ u.edges, p ∈ s.edges ∨ t ≤ p.1 ∨ t ≤ p.2)

private theorem newEdges_cut {t : ℕ} {r c : Option ℕ} {p : ℕ × ℕ}
    (hp : p ∈ newEdges r c t) : t ≤ p.1 ∨ t ≤ p.2 := by
  cases r <;> cases c <;> simp [newEdges] at hp <;> aesop

private theorem raw_grows {s u : Frame} {t : ℕ} {e : Letter}
    (he : rawStep s t e = some u) : EdgeGrowth t s u := by
  cases e with
  | none =>
    simp [rawStep] at he
    subst u
    constructor
    · intro p hp; exact List.mem_cons_of_mem _ hp
    · intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; exact Or.inr (Or.inl (le_refl _))
      · exact Or.inl h
  | some ij =>
    obtain ⟨i,j⟩ := ij
    cases hr : takeChoice i s.rows with
    | none => simp [rawStep,hr] at he
    | some a =>
      obtain ⟨r,rr⟩ := a
      cases hc : takeChoice j s.cols with
      | none => simp [rawStep,hr,hc] at he
      | some b =>
        obtain ⟨c,cc⟩ := b
        simp [rawStep,hr,hc] at he
        subst u
        constructor
        · intro p hp; exact List.mem_append_right _ hp
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact Or.inr (newEdges_cut h)
          · exact Or.inl h

private theorem step_grows {s u : Frame} {t : ℕ} {e : Letter}
    (he : step s t e = some u) : EdgeGrowth t s u := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at he
  | some v =>
    by_cases hw : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,hw] at he
      subst u
      exact raw_grows hr
    · simp [step,hr,hw] at he

private theorem run_grows {s u : Frame} {t : ℕ} {word : List Letter}
    (he : run s t word = some u) : EdgeGrowth t s u := by
  induction word generalizing s t with
  | nil =>
    simp [run] at he
    subst u
    exact ⟨fun _ h => h,fun _ h => Or.inl h⟩
  | cons e es ih =>
    cases hj : step s t e with
    | none => simp [run,hj] at he
    | some v =>
      simp [run,hj] at he
      have h1 := step_grows hj
      have h2 := ih he
      refine ⟨fun p hp => h2.1 p (h1.1 p hp),?_⟩
      intro p hp
      rcases h2.2 p hp with hold|hrow|hcol
      · exact h1.2 p hold
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

theorem prefix_of_encoding {N : ℕ} {π : Equiv.Perm (Fin N)} {xs ys : List Letter}
    (hc : Encodes π (xs++ys)) :
    ∃ s, run empty 0 xs = some s ∧ PrefixOf π xs.length s := by
  obtain ⟨hlen, edges, hclosed, hhost⟩ := hc
  obtain ⟨endRows,_⟩ := complete_projections hclosed
  rw [hlen] at endRows
  have hend : run empty 0 (xs++ys) = some ⟨[],[],edges⟩ := hclosed
  rw [run_append] at hend
  cases hx : run empty 0 xs with
  | none => simp [hx] at hend
  | some s =>
    simp [hx] at hend
    have hv : Valid xs.length s := by simpa using run_valid valid_empty hx
    have later := run_grows hend
    refine ⟨s,by first | exact hx | rfl,hv,?_⟩
    intro r c
    constructor
    · intro hp
      have hr := List.mem_range.mp (hv.1.mem_iff.mp (List.mem_append_right _ <|
        List.mem_map.mpr (show ∃ p ∈ s.edges, Prod.fst p = r from ⟨(r,c),hp,rfl⟩)))
      have hc' := List.mem_range.mp (hv.2.mem_iff.mp (List.mem_append_right _ <|
        List.mem_map.mpr (show ∃ p ∈ s.edges, Prod.snd p = c from ⟨(r,c),hp,rfl⟩)))
      have hg : (r,c) ∈ edges := later.1 _ hp
      have hrN : r < N := List.mem_range.mp (endRows.mem_iff.mp <|
        List.mem_map.mpr ⟨(r,c),hg,rfl⟩)
      let i : Fin N := ⟨r,hrN⟩
      have heq := eq_of_nodup_projection Prod.fst
        (endRows.nodup_iff.mpr List.nodup_range) (hhost i) hg rfl
      exact ⟨hr,hc',i,rfl,congrArg Prod.snd heq⟩
    · rintro ⟨hr,hc',i,rfl,rfl⟩
      rcases later.2 _ (hhost i) with h|h|h
      · exact h
      · exact False.elim ((Nat.not_le_of_lt hr) h)
      · exact False.elim ((Nat.not_le_of_lt hc') h)

end OeisA271648.Coding

/- Source module PermutationInverse. -/

namespace OeisA271648.Coding

open Scanner

private theorem nodup_left {α : Type*} {xs ys : List α} (h : (xs++ys).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hh,ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hin => hh (List.mem_append_left _ hin),ih ht⟩

private theorem list_bound {N : ℕ} (xs : List ℕ) (S : Finset (Fin N)) (hn : xs.Nodup)
    (hr : ∀ r ∈ xs, r < N) (hs : ∀ i : Fin N, i.val ∈ xs → i ∈ S) :
    xs.length ≤ S.card := by
  classical
  have hu : xs.toFinset ⊆ S.image Fin.val := by
    intro r hh
    have h := List.mem_toFinset.mp hh
    let i : Fin N := ⟨r,hr r h⟩
    exact Finset.mem_image.mpr ⟨i,hs i h,rfl⟩
  calc
    xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ (S.image Fin.val).card := Finset.card_le_card hu
    _ ≤ S.card := Finset.card_image_le

theorem width_at_prefix {N : ℕ} {π : Equiv.Perm (Fin N)} {s : Frame} {t : ℕ}
    (hp : PrefixOf π t s) (ht : t ≤ N) (hw : WidthFour π) :
    s.rows.length ≤ 4 ∧ s.cols.length ≤ 4 := by
  have hr := hp.1.1
  have hc := hp.1.2
  have ar : ∀ r ∈ s.rows, r < N := fun r h => lt_of_lt_of_le
    (List.mem_range.mp (hr.mem_iff.mp (List.mem_append_left _ h))) ht
  have ac : ∀ c ∈ s.cols, c < N := fun c h => lt_of_lt_of_le
    (List.mem_range.mp (hc.mem_iff.mp (List.mem_append_left _ h))) ht
  exact ⟨(list_bound _ _ (nodup_left (hr.nodup_iff.mpr List.nodup_range)) ar
    (fun i => (open_row_iff hp i).mp)).trans (hw t).1,
    (list_bound _ _ (nodup_left (hc.nodup_iff.mpr List.nodup_range)) ac
    (fun j => (open_col_iff hp j).mp)).trans (hw t).2⟩

private def earlier (t u : ℕ) : Option ℕ := if u < t then some u else none

private def incident {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) : List (ℕ × ℕ) :=
  if π i = i then [(i.val,i.val)] else
    newEdges (earlier i.val (π.symm i).val) (earlier i.val (π i).val) i.val

private theorem pair_membership (t u v r c : ℕ) :
    (r,c) ∈ newEdges (earlier t u) (earlier t v) t ↔
      (r=u ∧ u<t ∧ c=t) ∨ (r=t ∧ c=v ∧ v<t) := by
  by_cases hu : u<t <;> by_cases hv : v<t <;>
    simp [earlier,newEdges,hu,hv,Prod.mk.injEq] <;> aesop

private theorem incident_spec {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) (r c : ℕ) :
    (r,c) ∈ incident π i ↔ r ≤ i.val ∧ c ≤ i.val ∧ (r=i.val ∨ c=i.val) ∧ Graph π r c := by
  have gforward : Graph π i.val (π i).val := ⟨i,rfl,rfl⟩
  have gback : Graph π (π.symm i).val i.val := ⟨π.symm i,rfl,by simp⟩
  by_cases hself : π i = i
  · have gs : Graph π i.val i.val := ⟨i,rfl,congrArg Fin.val hself⟩
    simp only [incident,if_pos hself,List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨le_rfl,le_rfl,Or.inl rfl,gs⟩
    · rintro ⟨_,_,hr|hc,hg⟩
      · subst r; exact ⟨rfl,graph_col_unique hg gs⟩
      · subst c; exact ⟨graph_row_unique hg gs,rfl⟩
  · rw [incident,if_neg hself,pair_membership]
    have hv : (π i).val ≠ i.val := fun hh => hself (Fin.ext hh)
    have hu : (π.symm i).val ≠ i.val := by
      intro hn
      have hfin : π.symm i=i := Fin.ext hn
      have h := congrArg π hfin
      exact hself (by simpa using h.symm)
    constructor
    · rintro (⟨rfl,hlt,rfl⟩|⟨rfl,rfl,hlt⟩)
      · exact ⟨hlt.le,le_rfl,Or.inr rfl,gback⟩
      · exact ⟨le_rfl,hlt.le,Or.inl rfl,gforward⟩
    · rintro ⟨hr,hc,hborder,hg⟩
      rcases hborder with rfl|rfl
      · have he := graph_col_unique hg gforward
        exact Or.inr ⟨rfl,he,by omega⟩
      · have he := graph_row_unique hg gback
        exact Or.inl ⟨he,by omega,rfl⟩

private theorem prefix_extend {N : ℕ} {π : Equiv.Perm (Fin N)} {i : Fin N}
    {s u : Frame} (hp : PrefixOf π i.val s) (hv : Valid (i.val+1) u)
    (hedges : u.edges = incident π i ++ s.edges) : PrefixOf π (i.val+1) u := by
  refine ⟨hv,?_⟩
  intro r c
  rw [hedges,List.mem_append,incident_spec,hp.2]
  constructor
  · rintro (⟨hr,hc,_,hg⟩ | ⟨hr,hc,hg⟩) <;> exact ⟨by omega,by omega,hg⟩
  · rintro ⟨hr,hc,hg⟩
    by_cases ha : r=i.val
    · exact Or.inl ⟨by omega,by omega,Or.inl ha,hg⟩
    by_cases hb : c=i.val
    · exact Or.inl ⟨by omega,by omega,Or.inr hb,hg⟩
    exact Or.inr ⟨by omega,by omega,hg⟩

private theorem get_earlier (t u : ℕ) (xs : List ℕ) (hw : xs.length ≤ 4)
    (hm : u<t → u∈xs) : ∃ i : Option (Fin 4), ∃ rr, takeChoice i xs = some (earlier t u,rr) := by
  by_cases h : u<t
  · obtain ⟨k,ys,hy⟩ := bounded_choice_of_mem hw (hm h)
    exact ⟨some k,ys,by simpa [earlier,h] using hy⟩
  · exact ⟨none,xs,by simp [earlier,h,takeChoice]⟩

theorem next_of_width {N : ℕ} {π : Equiv.Perm (Fin N)} (hw : WidthFour π)
    {s : Frame} (i : Fin N) (hp : PrefixOf π i.val s) :
    ∃ e : Letter, ∃ u : Frame, step s i.val e = some u ∧ PrefixOf π (i.val+1) u := by
  have width := width_at_prefix hp i.isLt.le hw
  have hraw : ∃ e : Letter, ∃ u : Frame, rawStep s i.val e = some u ∧
      u.edges = incident π i ++ s.edges := by
    by_cases hself : π i=i
    · exact ⟨none,⟨s.rows,s.cols,(i.val,i.val)::s.edges⟩,rfl,by simp [incident,hself]⟩
    · have rmem : ((π.symm i).val < i.val) → (π.symm i).val ∈ s.rows := by
        intro h
        apply (open_row_iff hp (π.symm i)).mpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simp⟩
      have cmem : ((π i).val < i.val) → (π i).val ∈ s.cols := by
        intro h
        apply (open_col_iff hp (π i)).mpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simp⟩
      obtain ⟨ir,rr,hir⟩ := get_earlier _ _ _ width.1 rmem
      obtain ⟨ic,cc,hic⟩ := get_earlier _ _ _ width.2 cmem
      refine ⟨some (ir,ic), pairFrame s i.val (earlier i.val (π.symm i).val)
        (earlier i.val (π i).val) rr cc, ?_, ?_⟩
      · simp [rawStep,hir,hic]
      · simp [pairFrame,incident,hself]
  obtain ⟨e,u,he,hu⟩ := hraw
  have hp' := prefix_extend hp (rawStep_valid hp.1 he) hu
  have wh := width_at_prefix hp' i.isLt hw
  exact ⟨e,u,by simp [step,he,wh],hp'⟩

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

private theorem fill_to_end {N : ℕ} {π : Equiv.Perm (Fin N)} (hw : WidthFour π)
    (k : ℕ) {t : ℕ} {s : Frame} (ht : t+k=N) (hp : PrefixOf π t s) :
    ∃ word : List Letter, ∃ dest : Frame, word.length=k ∧
      run s t word = some dest ∧ PrefixOf π N dest := by
  induction k generalizing t s with
  | zero =>
    have hh : t=N := by omega
    subst t
    exact ⟨[],s,rfl,rfl,hp⟩
  | succ k ih =>
    let i : Fin N := ⟨t,by omega⟩
    obtain ⟨e,u,he,hu⟩ := next_of_width hw i hp
    obtain ⟨es,v,hlen,hv,hfinal⟩ := ih (t := t+1) (s := u) (by omega) hu
    refine ⟨e::es,v,by simp [hlen],?_,hfinal⟩
    change (step s i.val e).bind _ = _
    rw [he]
    exact hv

private theorem nil_of_no_mem {α : Type*} {xs : List α} (h : ∀ x, x ∉ xs) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact False.elim (h x (List.mem_cons_self))

theorem closed_at_final {N : ℕ} {π : Equiv.Perm (Fin N)} {s : Frame}
    (hp : PrefixOf π N s) : s.rows=[] ∧ s.cols=[] := by
  constructor
  · apply nil_of_no_mem
    intro r hr
    have hlt := List.mem_range.mp (hp.1.1.mem_iff.mp (List.mem_append_left _ hr))
    let i : Fin N := ⟨r,hlt⟩
    have hi := (open_row_iff hp i).mp hr
    exact (Nat.not_le_of_lt (π i).isLt) (Finset.mem_filter.mp hi).2.2
  · apply nil_of_no_mem
    intro c hc
    have hlt := List.mem_range.mp (hp.1.2.mem_iff.mp (List.mem_append_left _ hc))
    let j : Fin N := ⟨c,hlt⟩
    have hj := (open_col_iff hp j).mp hc
    exact (Nat.not_le_of_lt (π.symm j).isLt) (Finset.mem_filter.mp hj).2.2

theorem exists_encoding {N : ℕ} {π : Equiv.Perm (Fin N)} (hw : WidthFour π) :
    ∃ word : List Letter, Encodes π word := by
  obtain ⟨word,d,hlen,hr,hp⟩ := fill_to_end hw N (t := 0) (by simp) (prefix_empty π)
  have hc := closed_at_final hp
  have he : d=⟨[],[],d.edges⟩ := by
    cases d with
    | mk rows cols edges =>
      obtain ⟨hrows,hcols⟩ := hc
      simp_all
  refine ⟨word,hlen,d.edges,?_,?_⟩
  · exact hr.trans (congrArg some he)
  · intro i
    exact (hp.2 _ _).mpr ⟨i.isLt,(π i).isLt,i,rfl,rfl⟩

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

private theorem takeAt_mem {α : Type*} {xs ys : List α} {i : ℕ} {x : α}
    (h : takeAt i xs = some (x,ys)) : x ∈ xs :=
  (perm_takeAt h).mem_iff.mp (List.mem_cons_self)

private theorem takeAt_succ_inv {α : Type*} {xs zs : List α} {i : ℕ} {a x : α}
    (h : takeAt (i+1) (a::xs) = some (x,zs)) : ∃ ys, takeAt i xs = some (x,ys) := by
  cases hx : takeAt i xs with
  | none => simp [takeAt,hx] at h
  | some p =>
    obtain ⟨y,ys⟩ := p
    simp [takeAt,hx] at h
    exact ⟨ys,by rw [← h.1]⟩

private theorem takeAt_unique_index {α : Type*} {xs ys zs : List α} {i j : ℕ} {x : α}
    (hh : xs.Nodup) (hi : takeAt i xs = some (x,ys)) (hj : takeAt j xs = some (x,zs)) :
    i=j := by
  induction xs generalizing i j ys zs with
  | nil => cases i <;> simp [takeAt] at hi
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hh
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        obtain ⟨l,hl⟩ := takeAt_succ_inv hj
        have hax : a=x := congrArg Prod.fst (Option.some.inj hi)
        exact False.elim (hna (hax ▸ takeAt_mem hl))
    | succ i =>
      obtain ⟨l,hl⟩ := takeAt_succ_inv hi
      cases j with
      | zero =>
        have hax : a=x := congrArg Prod.fst (Option.some.inj hj)
        exact False.elim (hna (hax ▸ takeAt_mem hl))
      | succ j =>
        obtain ⟨k,hk⟩ := takeAt_succ_inv hj
        exact congrArg Nat.succ (ih hnd hl hk)

private theorem takeChoice_unique_index {xs ys zs : List ℕ} {a b : Option (Fin 4)}
    {q : Option ℕ} (hh : xs.Nodup) (hi : takeChoice a xs = some (q,ys))
    (hj : takeChoice b xs = some (q,zs)) : a=b := by
  cases a with
  | none =>
    simp [takeChoice] at hi
    cases b with
    | none => rfl
    | some j =>
      cases h : takeAt j.val xs with
      | none => simp [takeChoice,h] at hj
      | some p => simp [takeChoice,h,← hi.1] at hj
  | some i =>
    cases h : takeAt i.val xs with
    | none => simp [takeChoice,h] at hi
    | some p =>
      obtain ⟨x,l⟩ := p
      simp [takeChoice,h] at hi
      cases b with
      | none => simp [takeChoice,← hi.1] at hj
      | some j =>
        cases h' : takeAt j.val xs with
        | none => simp [takeChoice,h'] at hj
        | some p' =>
          obtain ⟨y,k⟩ := p'
          simp [takeChoice,h',← hi.1] at hj
          have hxy : y=x := hj.1
          subst y
          exact congrArg some (Fin.ext (takeAt_unique_index hh h h'))

private theorem selected_before {xs : List ℕ} {t : ℕ} {o : Option (Fin 4)} {r : Option ℕ}
    {rr : List ℕ} (hh : ∀ a ∈ xs, a<t) (h : takeChoice o xs = some (r,rr)) :
    ∀ a, r=some a → a<t := by
  rintro a rfl
  apply hh a
  exact (perm_takeChoice h).mem_iff.mp (List.mem_cons_self)

private theorem mem_added {t r c : ℕ} {ar ac : Option ℕ} :
    (r,c) ∈ newEdges ar ac t ↔ (ar = some r ∧ c=t) ∨ (r=t ∧ ac=some c) := by
  cases ar <;> cases ac <;> simp [newEdges,Prod.mk.injEq] <;> aesop

private theorem row_choice_value {N : ℕ} {π : Equiv.Perm (Fin N)} {i : Fin N}
    {s : Frame} {r c : Option ℕ} {rr cc : List ℕ} {ir : Option (Fin 4)}
    (hp : PrefixOf π i.val s) (hu : PrefixOf π (i.val+1) (pairFrame s i.val r c rr cc))
    (hr : takeChoice ir s.rows = some (r,rr)) :
    r = earlier i.val (π.symm i).val := by
  have hbound (a : ℕ) (ha : a∈s.rows) : a < i.val :=
    List.mem_range.mp (hp.1.1.mem_iff.mp (List.mem_append_left _ ha))
  have gback : Graph π (π.symm i).val i.val := ⟨π.symm i,rfl,by simp⟩
  cases r with
  | some a =>
    have hat := selected_before hbound hr a rfl
    have hn : (a,i.val) ∈ newEdges (some a) c i.val := mem_added.mpr (Or.inl ⟨rfl,rfl⟩)
    have hg := ((hu.2 _ _).mp (List.mem_append_left _ hn)).2.2
    have heq := graph_row_unique hg gback
    simp [earlier,← heq,hat]
  | none =>
    by_cases h : (π.symm i).val < i.val
    · have hfull := (hu.2 _ _).mpr ⟨by omega,by omega,gback⟩
      rcases List.mem_append.mp hfull with hn|ho
      · rcases mem_added.mp hn with hp'|hp'
        · cases hp'.1
        · omega
      · have hh := ((hp.2 _ _).mp ho).2.1
        omega
    · simp [earlier,h]

private theorem col_choice_value {N : ℕ} {π : Equiv.Perm (Fin N)} {i : Fin N}
    {s : Frame} {r c : Option ℕ} {rr cc : List ℕ} {ic : Option (Fin 4)}
    (hp : PrefixOf π i.val s) (hu : PrefixOf π (i.val+1) (pairFrame s i.val r c rr cc))
    (hc : takeChoice ic s.cols = some (c,cc)) :
    c = earlier i.val (π i).val := by
  have hbound (a : ℕ) (ha : a∈s.cols) : a < i.val :=
    List.mem_range.mp (hp.1.2.mem_iff.mp (List.mem_append_left _ ha))
  have gf : Graph π i.val (π i).val := ⟨i,rfl,rfl⟩
  cases c with
  | some a =>
    have hat := selected_before hbound hc a rfl
    have hn : (i.val,a) ∈ newEdges r (some a) i.val := mem_added.mpr (Or.inr ⟨rfl,rfl⟩)
    have hg := ((hu.2 _ _).mp (List.mem_append_left _ hn)).2.2
    have heq := graph_col_unique hg gf
    simp [earlier,← heq,hat]
  | none =>
    by_cases h : (π i).val < i.val
    · have hfull := (hu.2 _ _).mpr ⟨by omega,by omega,gf⟩
      rcases List.mem_append.mp hfull with hn|ho
      · rcases mem_added.mp hn with hp'|hp'
        · omega
        · cases hp'.2
      · have hh := ((hp.2 _ _).mp ho).1
        omega
    · simp [earlier,h]

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

private def Realizes {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Frame) (i : Fin N) :
    Letter → Prop
  | none => π i = i
  | some (ir,ic) => π i ≠ i ∧ ∃ rr cc,
      takeChoice ir s.rows = some (earlier i.val (π.symm i).val,rr) ∧
      takeChoice ic s.cols = some (earlier i.val (π i).val,cc)

private theorem raw_realizes {N : ℕ} {π : Equiv.Perm (Fin N)} {s u : Frame}
    {i : Fin N} {e : Letter} (hp : PrefixOf π i.val s) (hu : PrefixOf π (i.val+1) u)
    (he : rawStep s i.val e = some u) : Realizes π s i e := by
  cases e with
  | none =>
    simp [rawStep] at he
    subst u
    have hmem : (i.val,i.val) ∈ ((i.val,i.val)::s.edges) := List.mem_cons_self
    have hg := ((hu.2 _ _).mp hmem).2.2
    exact Fin.ext (graph_col_unique (show Graph π i.val (π i).val from ⟨i,rfl,rfl⟩) hg)
  | some ij =>
    obtain ⟨ir,ic⟩ := ij
    cases hr : takeChoice ir s.rows with
    | none => simp [rawStep,hr] at he
    | some a =>
      obtain ⟨r,rr⟩ := a
      cases hc : takeChoice ic s.cols with
      | none => simp [rawStep,hr,hc] at he
      | some b =>
        obtain ⟨c,cc⟩ := b
        simp [rawStep,hr,hc] at he
        subst u
        have hrs := row_choice_value hp hu hr
        have hcs := col_choice_value hp hu hc
        refine ⟨?_,rr,cc,by simpa [← hrs] using hr,by simpa [← hcs] using hc⟩
        intro hs
        have htarget : Graph π i.val i.val := ⟨i,rfl,congrArg Fin.val hs⟩
        have hnew := (hu.2 _ _).mpr ⟨by omega,by omega,htarget⟩
        rcases List.mem_append.mp hnew with hn|ho
        · rcases mem_added.mp hn with h|h
          · have hfixed : π.symm i = i := by
              simpa only [Equiv.symm_apply_apply] using (congrArg π.symm hs).symm
            have hi : r = none := by simpa [earlier,hfixed] using hrs
            simp [hi] at h
          · have hi : c=none := by simpa [earlier,hs] using hcs
            simp [hi] at h
        · have hh := ((hp.2 _ _).mp ho).1
          omega

private theorem event_unique {N : ℕ} {π : Equiv.Perm (Fin N)} {s u v : Frame}
    {i : Fin N} {e f : Letter} (hp : PrefixOf π i.val s)
    (hu : PrefixOf π (i.val+1) u) (hv : PrefixOf π (i.val+1) v)
    (he : step s i.val e = some u) (hf : step s i.val f = some v) : e=f := by
  have raw {a : Letter} {z : Frame} (h : step s i.val a = some z) :
      rawStep s i.val a = some z := by
    cases hr : rawStep s i.val a with
    | none => simp [step,hr] at h
    | some x =>
      by_cases hw : x.rows.length ≤ 4 ∧ x.cols.length ≤ 4
      · simp [step,hr,hw] at h
        subst z
        rfl
      · simp [step,hr,hw] at h
  have h1 := raw_realizes hp hu (raw he)
  have h2 := raw_realizes hp hv (raw hf)
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some b => exact False.elim (h2.1 h1)
  | some a =>
    cases f with
    | none => exact False.elim (h1.1 h2)
    | some b =>
      obtain ⟨ar,ac⟩ := a
      obtain ⟨br,bc⟩ := b
      obtain ⟨_,rr,cc,hra,hca⟩ := h1
      obtain ⟨_,ss,tt,hrb,hcb⟩ := h2
      have hrow := nodup_left (hp.1.1.nodup_iff.mpr List.nodup_range)
      have hcol := nodup_left (hp.1.2.nodup_iff.mpr List.nodup_range)
      have harg := takeChoice_unique_index hrow hra hrb
      have hcarg := takeChoice_unique_index hcol hca hcb
      subst br; subst bc
      rfl

private theorem prefix_one_step {N : ℕ} {π : Equiv.Perm (Fin N)} {pre tail : List Letter}
    {s : Frame} {e : Letter} (hcode : Encodes π (pre++e::tail))
    (hstate : run empty 0 pre = some s) :
    ∃ u, step s pre.length e = some u ∧ PrefixOf π (pre.length+1) u := by
  have hlong : Encodes π ((pre++[e])++tail) := by simpa [List.append_assoc] using hcode
  obtain ⟨u,hr,hp⟩ := prefix_of_encoding hlong
  rw [run_append,hstate] at hr
  exact ⟨u,by simpa [run] using hr,by simpa using hp⟩

theorem encoding_word_unique {N : ℕ} {π : Equiv.Perm (Fin N)} {xs ys : List Letter}
    (hx : Encodes π xs) (hy : Encodes π ys) : xs=ys := by
  suffices main : ∀ a pre b : List Letter, Encodes π (pre++a) →
      Encodes π (pre++b) → a=b by
    exact main xs [] ys hx hy
  intro a
  induction a with
  | nil =>
    intro pre b h0 h1
    have hlen := h0.1.trans h1.1.symm
    have hz : b.length=0 := by simpa using hlen.symm
    simpa using (List.length_eq_zero_iff.mp hz).symm
  | cons e es ih =>
    intro pre b h0 h1
    cases b with
    | nil =>
      have hlen := h0.1.trans h1.1.symm
      simp at hlen
    | cons f fs =>
      obtain ⟨s,hs,hp⟩ := prefix_of_encoding h0
      obtain ⟨u,he,hu⟩ := prefix_one_step h0 hs
      obtain ⟨v,hf,hv⟩ := prefix_one_step h1 hs
      have hlen := h0.1
      have ht : pre.length<N := by simp at hlen; omega
      let i : Fin N := ⟨pre.length,ht⟩
      have hef := event_unique (i := i) hp hu hv he hf
      subst f
      apply congrArg (List.cons e)
      apply ih (pre++[e]) fs
      · simpa [List.append_assoc] using h0
      · simpa [List.append_assoc] using h1

theorem unique_encoding {N : ℕ} {π : Equiv.Perm (Fin N)} (hw : WidthFour π) :
    ∃! word : List Letter, Encodes π word := by
  obtain ⟨word,hword⟩ := exists_encoding hw
  exact ⟨word,hword,fun _ h => encoding_word_unique h hword⟩

end OeisA271648.Coding

namespace OeisA271648.Coding

open Scanner

private theorem step_width {s u : Frame} {t : ℕ} {e : Letter}
    (h : step s t e = some u) : u.rows.length ≤ 4 ∧ u.cols.length ≤ 4 := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at h
  | some v =>
    by_cases hw : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,hw] at h
      subst u
      exact hw
    · simp [step,hr,hw] at h

private theorem run_width {s u : Frame} {t : ℕ} {word : List Letter}
    (hs : s.rows.length ≤ 4 ∧ s.cols.length ≤ 4) (h : run s t word = some u) :
    u.rows.length ≤ 4 ∧ u.cols.length ≤ 4 := by
  induction word generalizing s t with
  | nil => simp [run] at h; subst u; exact hs
  | cons e es ih =>
    cases ht : step s t e with
    | none => simp [run,ht] at h
    | some v =>
      simp [run,ht] at h
      exact ih (step_width ht) h

private theorem set_bound {N : ℕ} (S : Finset (Fin N)) (xs : List ℕ)
    (hp : ∀ i ∈ S, i.val∈xs) : S.card ≤ xs.length := by
  classical
  have hsub : S.image Fin.val ⊆ xs.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (hp i hi)
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ xs.toFinset.card := Finset.card_le_card hsub
    _ ≤ xs.length := List.toFinset_card_le xs

theorem width_of_encoding {N : ℕ} {π : Equiv.Perm (Fin N)} {word : List Letter}
    (h : Encodes π word) : WidthFour π := by
  intro t
  by_cases ht : t ≤ N
  · have hd : Encodes π (word.take t ++ word.drop t) := by simpa using h
    obtain ⟨s,hs,hp⟩ := prefix_of_encoding hd
    have hlen : (word.take t).length=t := by simp [List.length_take,h.1,Nat.min_eq_left ht]
    rw [hlen] at hp
    have hw := run_width (show empty.rows.length ≤ 4 ∧ empty.cols.length ≤ 4 from by decide) hs
    exact ⟨(set_bound _ s.rows (fun i _ => (open_row_iff hp i).mpr (by assumption))).trans hw.1,
      (set_bound _ s.cols (fun j _ => (open_col_iff hp j).mpr (by assumption))).trans hw.2⟩
  · have hz (σ : Equiv.Perm (Fin N)) : openRows σ t=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2.2
      have := (σ i).isLt
      omega
    simp [openCols,hz]

abbrev BoundedHost (N : ℕ) := {π : Equiv.Perm (Fin N) // WidthFour π}
abbrev ClosedWord (N : ℕ) :=
  {word : List Letter // word.length=N ∧ ∃ edges, Complete word edges}

noncomputable def wordOf {N : ℕ} (π : BoundedHost N) : ClosedWord N := by
  classical
  let h := exists_encoding π.property
  let w := Classical.choose h
  have hw : Encodes π.val w := Classical.choose_spec h
  exact ⟨w, hw.1, hw.2.choose, hw.2.choose_spec.1⟩

theorem wordOf_encodes {N : ℕ} (π : BoundedHost N) : Encodes π.val (wordOf π).val :=
  Classical.choose_spec (exists_encoding π.property)

noncomputable def hostOf {N : ℕ} (word : ClosedWord N) : BoundedHost N := by
  classical
  let hw := complete_unique_permutation word.property.1 word.property.2.choose_spec
  let π := Classical.choose hw.exists
  have hp : Encodes π word.val := Classical.choose_spec hw.exists
  exact ⟨π,width_of_encoding hp⟩

theorem hostOf_encodes {N : ℕ} (word : ClosedWord N) : Encodes (hostOf word).val word.val :=
  Classical.choose_spec (complete_unique_permutation word.property.1 word.property.2.choose_spec).exists

noncomputable def codingEquiv (N : ℕ) : BoundedHost N ≃ ClosedWord N where
  toFun := wordOf
  invFun := hostOf
  left_inv π := by
    apply Subtype.ext
    have hu := complete_unique_permutation (wordOf π).property.1 (wordOf π).property.2.choose_spec
    exact hu.unique (hostOf_encodes _) (wordOf_encodes π)
  right_inv word := by
    apply Subtype.ext
    exact encoding_word_unique (wordOf_encodes _) (hostOf_encodes word)

end OeisA271648.Coding

/- Source module HostWordCount. -/

namespace OeisA271648.Coding

open Scanner

private def getWord {N : ℕ} (w : List Letter) (h : w.length=N) : Fin N → Letter :=
  fun i => w.get (Fin.cast h.symm i)

private theorem ofFn_getWord {N : ℕ} (w : List Letter) (h : w.length=N) :
    List.ofFn (getWord w h) = w := by
  subst N
  change List.ofFn w.get = w
  exact List.ofFn_get w

private theorem function_eq_of_word_eq {N : ℕ} {f g : Fin N → Letter}
    (h : List.ofFn f = List.ofFn g) : f=g :=
  List.ofFn_injective h

private noncomputable def uniqueEquiv {α β : Type*} (R : α → β → Prop)
    (hforward : ∀ a, ∃! b, R a b) (hbackward : ∀ b, ∃! a, R a b) : α ≃ β := by
  classical
  let f a := Classical.choose (hforward a).exists
  let g b := Classical.choose (hbackward b).exists
  have hf a : R a (f a) := Classical.choose_spec (hforward a).exists
  have hg b : R (g b) b := Classical.choose_spec (hbackward b).exists
  exact ⟨f,g,fun a => (hbackward (f a)).unique (hg _) (hf _),
    fun b => (hforward (g b)).unique (hf _) (hg _)⟩

set_option maxHeartbeats 0 in
/-- Transport the existential recognition test to cardinalities without
counting either markings or embeddings. -/
theorem count_by_recognition {N : ℕ} (good : Equiv.Perm (Fin N) → Prop)
    {hosts : Finset (Equiv.Perm (Fin N))} {words : Finset (Fin N → Letter)}
    (host_spec : ∀ π, π ∈ hosts ↔ good π)
    (word_spec : ∀ f, f ∈ words ↔ Recognized (List.ofFn f))
    (hwidth : ∀ π, good π → WidthFour π)
    (hclosed : ∀ w : List Letter, Recognized w → ∃ edges, Complete w edges)
    (hagrees : ∀ (π : Equiv.Perm (Fin N)) (w : List Letter),
      Encodes π w → (good π ↔ Recognized w)) :
    hosts.card = words.card := by
  classical
  let R (a : ↥hosts) (b : ↥words) := Encodes a.val (List.ofFn b.val)
  have forward (a : ↥hosts) : ∃! b : ↥words, R a b := by
    have ha : good a.val := (host_spec a.val).mp a.property
    obtain ⟨w,hw⟩ := exists_encoding (hwidth a.val ha)
    let f := getWord w hw.1
    have hf : List.ofFn f=w := ofFn_getWord w hw.1
    have hrec := (hagrees a.val w hw).mp ha
    have hfm : f ∈ words := (word_spec f).mpr (by rwa [hf])
    let b : ↥words := ⟨f,hfm⟩
    have hb : R a b := by change Encodes a.val (List.ofFn f); rw [hf]; exact hw
    refine ⟨b,hb,?_⟩
    intro b' hb'
    exact Subtype.ext (function_eq_of_word_eq (encoding_word_unique hb' hb))
  have backward (b : ↥words) : ∃! a : ↥hosts, R a b := by
    have hb : Recognized (List.ofFn b.val) := (word_spec b.val).mp b.property
    obtain ⟨edges,he⟩ := hclosed _ hb
    obtain ⟨π,hπ,hu⟩ := complete_unique_permutation (show (List.ofFn b.val).length = N by simp) he
    have hm : π∈hosts := (host_spec π).mpr ((hagrees π _ hπ).mpr hb)
    exact ⟨⟨π,hm⟩,hπ,fun a ha => Subtype.ext (hu a.val ha)⟩
  have result := Fintype.card_congr (uniqueEquiv R forward backward)
  exact (Fintype.card_coe hosts).symm.trans (result.trans (Fintype.card_coe words))

set_option maxHeartbeats 0 in
theorem countHosts_eq_countWords (n : ℕ)
    (hwidth : ∀ π, ContainsPairs n π → WidthFour π)
    (hclosed : ∀ w : List Letter, Recognized w → ∃ edges, Complete w edges)
    (hagrees : ∀ (π : Equiv.Perm (Fin (2*n+3))) (w : List Letter),
      Encodes π w → (ContainsPairs n π ↔ Recognized w)) :
    countHosts n = countWords (2*n+3) := by
  unfold countHosts countWords
  apply count_by_recognition (ContainsPairs n) (hwidth := hwidth) (hclosed := hclosed) (hagrees := hagrees)
  · intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end OeisA271648.Coding

/- Source module RecognizedComplete. -/

namespace OeisA271648.Coding

open Scanner

/-- The frontier part of a colored step before applying the freshness and width
checks. The accepted case and its row bound can be read directly from advance. -/
private def frontier (rows cols : List Demand) (row col rd cd : Demand) :
    Letter → Option (List Demand × List Demand)
  | none => if rd == col then some (rows, cols) else none
  | some (i,j) => do
    let xr ← consume rows i col
    let xc ← consume cols j row
    pure (if j.isNone then xr ++ [rd] else xr, if i.isNone then xc ++ [cd] else xc)

private theorem advance_frontier {m d : Mark} {odd er ec : Bool} {e : Letter}
    (h : advance m odd e er ec = some d) :
    frontier (m.rows.map lower) (m.cols.map lower) (rank er m.usedRows)
      (rank ec m.usedCols) (demand er odd m.usedRows) (demand ec odd m.usedCols) e =
      some (d.rows, d.cols) ∧ d.rows.length ≤ 4 := by
  let nr := m.usedRows + er.toNat
  let nc := m.usedCols + ec.toNat
  let f := frontier (m.rows.map lower) (m.cols.map lower) (rank er m.usedRows)
    (rank ec m.usedCols) (demand er odd m.usedRows) (demand ec odd m.usedCols) e
  have he : advance m odd e er ec = (if 3 < nr || 3 < nc then none else
    f.bind (fun (rr,cc) => if rr.length ≤ 4 && rr.all (fresh nc) && cc.all (fresh nr)
      then some (⟨nr,nc,rr,cc⟩ : Mark) else none)) := by
    dsimp only [f,nr,nc]
    cases e with
    | none =>
      cases heq : demand er odd m.usedRows == rank ec m.usedCols <;>
        simp [advance,frontier,heq]
    | some ej =>
      rcases ej with ⟨i,j⟩
      cases hx : consume (m.rows.map lower) i (rank ec m.usedCols) <;>
        cases hy : consume (m.cols.map lower) j (rank er m.usedRows) <;>
        simp [advance,frontier,hx,hy]
  rw [he] at h
  change f = some (d.rows, d.cols) ∧ d.rows.length ≤ 4
  split at h
  · contradiction
  · cases hf : f with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨rr,cc⟩
      simp only [hf, Option.bind_some] at h
      have hbound : rr.length ≤ 4 := by
        by_contra hbad
        simp [hbad] at h
      split at h
      · cases h
        exact ⟨rfl, hbound⟩
      · contradiction

private theorem consume_sizes {ys rest : List Demand} {xs : List ℕ}
    {i : Option (Fin 4)} {p : Demand} (hl : xs.length = ys.length)
    (hc : consume ys i p = some rest) :
    ∃ a out, takeChoice i xs = some (a,out) ∧ a.isNone = i.isNone ∧
      out.length = rest.length := by
  cases i with
  | none =>
    change some ys = some rest at hc
    cases hc
    exact ⟨none, xs, rfl, rfl, hl⟩
  | some i =>
    have hi : i.val < ys.length := by
      by_contra hb
      have hn : ys[i.val]? = none := List.getElem?_eq_none (by omega)
      simp [consume, hn] at hc
    have hx : i.val < xs.length := by omega
    have hrest : rest = ys.eraseIdx i.val := by
      cases hcmp : ys[i.val]? == some p with
      | false => simp [consume,hcmp] at hc
      | true => exact (by simpa [consume,hcmp] using hc.symm)
    refine ⟨some xs[i.val], xs.eraseIdx i.val, ?_, rfl, ?_⟩
    · simp [takeChoice, takeAt_eq, hx]
    · rw [hrest, List.length_eraseIdx_of_lt hx, List.length_eraseIdx_of_lt hi, hl]

private theorem uncolored_frontier {s : Frame} {rows cols rr cc : List Demand}
    {r c rd cd : Demand} {e : Letter} (t : ℕ)
    (hr : s.rows.length = rows.length) (hc : s.cols.length = cols.length)
    (hf : frontier rows cols r c rd cd e = some (rr,cc)) :
    ∃ u, rawStep s t e = some u ∧ u.rows.length = rr.length ∧ u.cols.length = cc.length := by
  cases e with
  | none =>
    cases hcmp : rd == c with
    | false => simp [frontier,hcmp] at hf
    | true =>
      have heq : (rows,cols) = (rr,cc) := by simpa [frontier,hcmp] using hf
      have hr' : rows = rr := congrArg Prod.fst heq
      have hc' : cols = cc := congrArg Prod.snd heq
      exact ⟨⟨s.rows,s.cols,(t,t)::s.edges⟩,rfl,hr.trans (congrArg List.length hr'),
        hc.trans (congrArg List.length hc')⟩
  | some pair =>
    rcases pair with ⟨i,j⟩
    cases hx : consume rows i c with
    | none => simp [frontier,hx] at hf
    | some xr =>
      cases hy : consume cols j r with
      | none => simp [frontier,hx,hy] at hf
      | some xc =>
        obtain ⟨a,ar,ha,hai,hal⟩ := consume_sizes hr hx
        obtain ⟨b,ac,hb,hbj,hbl⟩ := consume_sizes hc hy
        have hp : (if j.isNone then xr ++ [rd] else xr,
            if i.isNone then xc ++ [cd] else xc) = (rr,cc) := by
          simpa [frontier,hx,hy] using hf
        cases hp
        refine ⟨pairFrame s t a b ar ac, by simp [rawStep,ha,hb], ?_, ?_⟩
        · cases hj : j.isNone <;> simp [pairFrame,keepFresh,hbj,hj,hal]
        · cases hi : i.isNone <;> simp [pairFrame,keepFresh,hai,hi,hbl]

private theorem valid_equal_lengths {s : Frame} {t : ℕ} (h : Valid t s) :
    s.rows.length = s.cols.length := by
  have h1 := h.1.length_eq
  have h2 := h.2.length_eq
  simp [RowSlots,ColSlots] at h1 h2
  omega

private theorem step_of_advance {s : Frame} {m d : Mark} {t : ℕ} {odd er ec : Bool} {e : Letter}
    (hv : Valid t s) (hr : s.rows.length = m.rows.length) (hc : s.cols.length = m.cols.length)
    (ha : advance m odd e er ec = some d) :
    ∃ u, step s t e = some u ∧ u.rows.length = d.rows.length ∧ u.cols.length = d.cols.length := by
  obtain ⟨hf, hbound⟩ := advance_frontier ha
  obtain ⟨u, hu, hru, hcu⟩ := uncolored_frontier (s := s) t (by simpa using hr) (by simpa using hc) hf
  have he := valid_equal_lengths (rawStep_valid hv hu)
  have hbr : u.rows.length ≤ 4 := by omega
  have hbc : u.cols.length ≤ 4 := by omega
  exact ⟨u, by simp [step, hu, hbr, hbc], hru, hcu⟩

private theorem closed_of_acceptsFrom {s : Frame} {m : Mark} {t : ℕ} {odd : Bool}
    (w : List Letter) (hv : Valid t s) (hr : s.rows.length = m.rows.length)
    (hc : s.cols.length = m.cols.length) (ha : acceptsFrom m odd w) :
    ∃ edges, run s t w = some ⟨[], [], edges⟩ := by
  induction w generalizing s m t odd with
  | nil =>
    obtain ⟨hm, _⟩ := ha
    subst m
    have hrow : s.rows = [] := List.length_eq_zero_iff.mp (by simpa [finalMark] using hr)
    have hcol : s.cols = [] := List.length_eq_zero_iff.mp (by simpa [finalMark] using hc)
    refine ⟨s.edges, ?_⟩
    cases s
    simp_all [run]
  | cons e es ih =>
    obtain ⟨er,ec,d,hd,ht⟩ := ha
    obtain ⟨u,hu,hru,hcu⟩ := step_of_advance hv hr hc hd
    obtain ⟨edges,he⟩ := ih (step_valid hv hu) hru hcu ht
    exact ⟨edges, by simpa [run,hu] using he⟩

/-- Thus every accepted word defines a closed uncolored matching, even when
no underlying permutation has yet been supplied. -/
theorem recognized_complete {w : List Letter} (h : Recognized w) :
    ∃ edges, Complete w edges :=
  closed_of_acceptsFrom w valid_empty rfl rfl h

end OeisA271648.Coding

/- Source module OccurrenceEmbedding. -/

namespace OeisA271648

/-- Swapping the two elements in each consecutive pair is an involution. -/
theorem pairPatternRank_involutive (i : ℕ) :
    pairPatternRank (pairPatternRank i) = i := by
  unfold pairPatternRank
  omega

/-- The paired pattern acts on the selected positions, including when n=0. -/
def pairSwap {n : ℕ} (i : Fin (2*n)) : Fin (2*n) :=
  ⟨pairPatternRank i.val, by
    have hi := i.isLt
    unfold pairPatternRank
    omega⟩

@[simp] theorem pairSwap_val {n : ℕ} (i : Fin (2*n)) :
    (pairSwap i).val = pairPatternRank i.val := rfl

@[simp] theorem pairSwap_pairSwap {n : ℕ} (i : Fin (2*n)) :
    pairSwap (pairSwap i) = i :=
  Fin.ext (pairPatternRank_involutive i.val)

/-- The retained rows and retained columns, each in increasing order.
The host matches their ranks by the consecutive-pair involution. -/
def MatchedEmbeddings (n : ℕ) (π : Equiv.Perm (Fin (2*n+3))) : Prop :=
  ∃ rows cols : Fin (2*n) → Fin (2*n+3),
    StrictMono rows ∧ StrictMono cols ∧ ∀ i, π (rows i) = cols (pairSwap i)

theorem containsPairs_iff_matchedEmbeddings {n : ℕ} (π : Equiv.Perm (Fin (2*n+3))) :
    ContainsPairs n π ↔ MatchedEmbeddings n π := by
  constructor
  · rintro ⟨rows, hr, ho⟩
    refine ⟨rows, fun i => π (rows (pairSwap i)), hr, ?_, ?_⟩
    · intro i j hij
      apply (ho (pairSwap i) (pairSwap j)).2
      change pairPatternRank (pairPatternRank i.val) < pairPatternRank (pairPatternRank j.val)
      simpa only [pairPatternRank_involutive] using (show i.val < j.val from hij)
    · intro i
      simp
  · rintro ⟨rows, cols, hr, hc, matched⟩
    refine ⟨rows, hr, ?_⟩
    intro i j
    rw [matched i, matched j]
    exact hc.lt_iff_lt

/-- Two later entries cannot both be inverted against the same retained row. -/
theorem unique_later_inversion {i j k : ℕ}
    (hij : i < j) (hik : i < k)
    (hji : pairPatternRank j < pairPatternRank i)
    (hki : pairPatternRank k < pairPatternRank i) : j = k := by
  unfold pairPatternRank at *
  omega

theorem matchedEmbeddings_symm {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : MatchedEmbeddings n π) : MatchedEmbeddings n π.symm := by
  obtain ⟨rows,cols,hr,hc,hm⟩ := h
  refine ⟨cols,rows,hc,hr,?_⟩
  intro i
  apply π.injective
  simpa using (hm (pairSwap i)).symm

def forwardCut {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val < t ∧ t ≤ (π i).val

def backwardCut {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => t ≤ i.val ∧ (π i).val < t

/-- The two directed crossings of a diagonal cut have the same cardinality. -/
theorem cut_card_eq {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) :
    (forwardCut π t).card = (backwardCut π t).card := by
  classical
  let I : Finset (Fin N) := Finset.univ.filter fun i => i.val < t
  let J := I.map π.symm.toEmbedding
  have hI (x : Fin N) : x ∈ I ↔ x.val < t := by simp [I]
  have hJ (x : Fin N) : x ∈ J ↔ (π x).val < t := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
      change π.symm y = x at he
      subst x
      simpa using (hI y).mp hy
    · intro hx
      exact Finset.mem_map.mpr ⟨π x, (hI _).mpr hx, π.symm_apply_apply x⟩
  have hf : forwardCut π t = I \ (I ∩ J) := by
    ext x
    simp [forwardCut, hI, hJ] <;> omega
  have hb : backwardCut π t = J \ (I ∩ J) := by
    ext x
    simp [backwardCut, hI, hJ] <;> omega
  rw [hf,hb,Finset.card_sdiff_of_subset (Finset.inter_subset_left),
    Finset.card_sdiff_of_subset (Finset.inter_subset_right)]
  simp [J]

/-- At most three rows lie outside a retained embedding. -/
private theorem lost_at_most_three {n : ℕ} {rows : Fin (2*n) → Fin (2*n+3)}
    (hr : StrictMono rows) (s : Finset (Fin (2*n+3))) :
    s.card ≤ (s ∩ Finset.univ.image rows).card + 3 := by
  classical
  let R := Finset.univ.image rows
  let U := (Finset.univ : Finset (Fin (2*n+3))) \ R
  have hR : R.card = 2*n := by
    simpa [R] using Finset.card_image_of_injective (Finset.univ : Finset (Fin (2*n))) hr.injective
  have hU : U.card = 3 := by
    rw [show U = Finset.univ \ R from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),hR]
    simp
  have sub : s ⊆ (s ∩ R) ∪ U := by
    intro i hi
    by_cases h : i ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  exact (Finset.card_le_card sub).trans (by simpa [hU] using Finset.card_union_le (s ∩ R) U)

theorem forwardCut_le_four {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : MatchedEmbeddings n π) (t : ℕ) : (forwardCut π t).card ≤ 4 := by
  classical
  obtain ⟨rows,cols,hr,hc,hm⟩ := h
  by_contra! hlarge
  let F := forwardCut π t
  let R := backwardCut π t
  let E := Finset.univ.image rows
  have cf : (F ∩ E).card ≥ 2 := by
    have h := lost_at_most_three hr F
    change 4 < F.card at hlarge
    change F.card ≤ (F ∩ E).card + 3 at h
    omega
  have cr : (R ∩ E).card ≥ 2 := by
    have h := lost_at_most_three hr R
    have he : F.card = R.card := cut_card_eq π t
    change R.card ≤ (R ∩ E).card + 3 at h
    change 4 < F.card at hlarge
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (F ∩ E).card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (R ∩ E).card by omega)
  have erased := Finset.card_erase_of_mem hb
  obtain ⟨c,hce⟩ := Finset.card_pos.mp (show 0 < ((R ∩ E).erase b).card by omega)
  obtain ⟨hne,hcc⟩ := Finset.mem_erase.mp hce
  obtain ⟨haf,hae⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbr,hbe⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcr,hce'⟩ := Finset.mem_inter.mp hcc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hae
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hbe
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hce'
  obtain ⟨hi,hpi⟩ := (Finset.mem_filter.mp haf).2
  obtain ⟨hj,hpj⟩ := (Finset.mem_filter.mp hbr).2
  obtain ⟨hk,hpk⟩ := (Finset.mem_filter.mp hcr).2
  have ij : i < j := hr.lt_iff_lt.mp (show (rows i).val < (rows j).val by omega)
  have ik : i < k := hr.lt_iff_lt.mp (show (rows i).val < (rows k).val by omega)
  rw [hm i] at hpi
  rw [hm j] at hpj
  rw [hm k] at hpk
  have ji : pairSwap j < pairSwap i := hc.lt_iff_lt.mp
    (show (cols (pairSwap j)).val < (cols (pairSwap i)).val by omega)
  have ki : pairSwap k < pairSwap i := hc.lt_iff_lt.mp
    (show (cols (pairSwap k)).val < (cols (pairSwap i)).val by omega)
  have eq : j = k := Fin.ext (unique_later_inversion ij ik ji ki)
  exact hne (congrArg rows eq.symm)

theorem both_cut_widths {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : ContainsPairs n π) (t : ℕ) :
    (forwardCut π t).card ≤ 4 ∧ (forwardCut π.symm t).card ≤ 4 := by
  have he := (containsPairs_iff_matchedEmbeddings π).mp h
  exact ⟨forwardCut_le_four he t,forwardCut_le_four (matchedEmbeddings_symm he) t⟩

end OeisA271648

/- Source module RankMarking. -/

namespace OeisA271648

/-- Number of surplus indices in the half-open prefix [0,t). -/
def extrasBefore (f : Nat → Bool) (t : Nat) : Nat :=
  ((Finset.range t).filter fun i => f i = true).card

/-- Zero-based retained rank at an index which is not surplus. -/
def retainedIdx (f : Nat → Bool) (i : Nat) : Nat := i - extrasBefore f i

def retainedSet (f : Nat → Bool) (t : Nat) : Finset Nat :=
  (Finset.range t).filter fun i => f i ≠ true

@[simp] theorem extrasBefore_zero (f : Nat → Bool) : extrasBefore f 0 = 0 := by
  simp [extrasBefore]

theorem extrasBefore_succ (f : Nat → Bool) (t : Nat) :
    extrasBefore f (t+1) = extrasBefore f t + (f t).toNat := by
  unfold extrasBefore
  rw [Finset.range_add_one]
  cases he : f t <;> simp [he, Finset.filter_insert]

theorem extrasBefore_le (f : Nat → Bool) (t : Nat) : extrasBefore f t ≤ t := by
  simpa [extrasBefore] using Finset.card_filter_le (Finset.range t) (fun i => f i = true)

theorem extrasBefore_mono (f : Nat → Bool) : Monotone (extrasBefore f) :=
  monotone_nat_of_le_succ fun t => by rw [extrasBefore_succ]; omega

theorem retainedIdx_succ (f : Nat → Bool) (t : Nat) :
    retainedIdx f (t+1) = retainedIdx f t + (!f t).toNat := by
  have hl := extrasBefore_le f t
  unfold retainedIdx
  rw [extrasBefore_succ]
  cases he : f t <;> simp [he] <;> omega

theorem retainedIdx_mono (f : Nat → Bool) : Monotone (retainedIdx f) :=
  monotone_nat_of_le_succ fun t => by rw [retainedIdx_succ]; omega

/-- A required retained partner lying on or after the cut has a fresh rank. -/
theorem retainedIdx_fresh (f : Nat → Bool) {t j : Nat} (ht : t ≤ j) :
    -(extrasBefore f t : ℤ) < (retainedIdx f j : ℤ) + 1 - (t : ℤ) := by
  have h0 := extrasBefore_le f t
  have hm : t - extrasBefore f t ≤ retainedIdx f j := retainedIdx_mono f ht
  omega

theorem retainedIdx_fresh_iff (f : Nat → Bool) {t j : Nat} (hj : f j = false) :
    (-(extrasBefore f t : ℤ) < (retainedIdx f j : ℤ) + 1 - (t : ℤ)) ↔ t ≤ j := by
  refine ⟨?_, retainedIdx_fresh f⟩
  intro hf
  by_contra hh
  have hlt : j+1 ≤ t := by omega
  have hm : retainedIdx f (j+1) ≤ t - extrasBefore f t := retainedIdx_mono f hlt
  rw [retainedIdx_succ, hj] at hm
  simp only [Bool.not_false, Bool.toNat_true] at hm
  have h0 := extrasBefore_le f t
  omega

private theorem partition (f : Nat → Bool) (t : Nat) :
    extrasBefore f t + (retainedSet f t).card = t := by
  simpa [extrasBefore, retainedSet] using
    Finset.card_filter_add_card_filter_not (s := Finset.range t) (fun i => f i = true)

theorem retainedIdx_eq_card (f : Nat → Bool) (i : Nat) :
    retainedIdx f i = (retainedSet f i).card := by
  have := partition f i
  unfold retainedIdx
  omega

theorem extrasBefore_congr {f g : Nat → Bool} {t : Nat}
    (hf : ∀ i < t, f i = g i) : extrasBefore f t = extrasBefore g t := by
  unfold extrasBefore
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [hf i (Finset.mem_range.mp hi)]

/-- The three (or, generally, N-k) omitted indices of an embedding. -/
def embExtras {N k : Nat} (r : Fin k → Fin N) (i : Nat) : Bool :=
  if i < N then decide (¬ ∃ j, (r j).val = i) else false

theorem embExtras_false_iff {N k : Nat} (r : Fin k → Fin N) {i : Nat} (hi : i < N) :
    embExtras r i = false ↔ ∃ j, (r j).val = i := by
  simp [embExtras, hi]

@[simp] theorem embExtras_apply {N k : Nat} (r : Fin k → Fin N) (j : Fin k) :
    embExtras r (r j).val = false :=
  (embExtras_false_iff r (r j).isLt).mpr ⟨j, rfl⟩

private theorem retained_image {N k : Nat} (r : Fin k → Fin N) (t : Nat) (ht : t ≤ N) :
    retainedSet (embExtras r) t =
      (Finset.univ.filter (fun j : Fin k => (r j).val < t)).image (fun j => (r j).val) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hit, hn⟩ := Finset.mem_filter.mp hi
    have hil := Finset.mem_range.mp hit
    have hfalse : embExtras r i = false := by
      cases hx : embExtras r i <;> simp_all
    obtain ⟨j, hj⟩ := (embExtras_false_iff r (by omega)).mp hfalse
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hil⟩, hj⟩
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, by simp⟩

theorem extrasBefore_embExtras {N k : Nat} {r : Fin k → Fin N} (hr : StrictMono r) :
    extrasBefore (embExtras r) N = N-k := by
  have hcard : (retainedSet (embExtras r) N).card = k := by
    rw [retained_image r N le_rfl, Finset.card_image_of_injective _ (fun _ _ h => hr.injective (Fin.ext h))]
    have hfilter : Finset.univ.filter (fun j : Fin k => (r j).val < N) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ => (r j).isLt
    simp [hfilter]
  have := partition (embExtras r) N
  omega

theorem retainedIdx_embExtras {N k : Nat} {r : Fin k → Fin N} (hr : StrictMono r) (j : Fin k) :
    retainedIdx (embExtras r) (r j).val = j.val := by
  rw [retainedIdx_eq_card, retained_image r _ (Nat.le_of_lt (r j).isLt),
    Finset.card_image_of_injective _ (fun _ _ h => hr.injective (Fin.ext h))]
  have hfilter : Finset.univ.filter (fun a : Fin k => (r a).val < (r j).val) = Finset.Iio j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hr.lt_iff_lt
  rw [hfilter, Fin.card_Iio]

/-- Finite surplus markings and their canonical strictly increasing embeddings. -/
theorem exists_embedding_of_marking {N k : Nat} (f : Nat → Bool) (hk : k ≤ N)
    (hc : extrasBefore f N = N-k) :
    ∃ r : Fin k → Fin N, StrictMono r ∧
      (∀ i < N, embExtras r i = f i) ∧
      (∀ j, retainedIdx f (r j).val = j.val) ∧
      (∀ i : Fin N, f i.val = false ↔ ∃ j, r j = i) := by
  let s := retainedSet f N
  have hcard : s.card = k := by
    have := partition f N
    dsimp [s]
    omega
  let e := s.orderEmbOfFin hcard
  have he (j : Fin k) : e j ∈ s := s.orderEmbOfFin_mem hcard j
  let r : Fin k → Fin N := fun j => ⟨e j, Finset.mem_range.mp (Finset.mem_filter.mp (he j)).1⟩
  have hmono : StrictMono r := fun _ _ h => e.strictMono h
  have covers (i : Fin N) : f i.val = false ↔ ∃ j, r j = i := by
    constructor
    · intro hf
      have his : i.val ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, by simp [hf]⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hcard).surjective ⟨i.val, his⟩
      exact ⟨j, Fin.ext (by simpa [r,e] using congrArg Subtype.val hj)⟩
    · rintro ⟨j, rfl⟩
      have hne := (Finset.mem_filter.mp (he j)).2
      change f (e j) = false
      cases h : f (e j) <;> simp_all
  have agree (i : Nat) (hi : i < N) : embExtras r i = f i := by
    have hh : embExtras r i = false ↔ f i = false := by
      rw [embExtras_false_iff r hi, covers (⟨i, hi⟩ : Fin N)]
      exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    cases hx : embExtras r i <;> cases hy : f i <;> simp_all
  refine ⟨r, hmono, agree, ?_, covers⟩
  intro j
  have hpre : extrasBefore (embExtras r) (r j).val = extrasBefore f (r j).val :=
    extrasBefore_congr fun i hi => agree i (Nat.lt_trans hi (r j).isLt)
  simpa only [retainedIdx, hpre] using retainedIdx_embExtras hmono j

end OeisA271648

/- Source module MarkedStep. -/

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

/- Source module MarkedOccurrence. -/

namespace OeisA271648.Marked

open Scanner Coding

private theorem step_raw {s u : Frame} {t : ℕ} {e : Letter} (hs : step s t e = some u) :
    rawStep s t e = some u ∧ u.rows.length ≤ 4 := by
  cases hr : rawStep s t e with
  | none => simp [step,hr] at hs
  | some v =>
    by_cases h : v.rows.length ≤ 4 ∧ v.cols.length ≤ 4
    · simp [step,hr,h] at hs
      subst u
      first | exact ⟨rfl,h.1⟩ | exact ⟨hr,h.1⟩
    · simp [step,hr,h] at hs

private theorem all_good_open {N : ℕ} {π : Equiv.Perm (Fin N)} {rf cf : ℕ → Bool}
    {t : ℕ} {s : Frame} (hm : HostMarks π rf cf) (hp : PrefixOf π t s)
    (ht : t ≤ N) (hw : s.rows.length ≤ 4) : GoodOpen rf cf t s := by
  obtain ⟨hr,hc,hg⟩ := hm
  refine ⟨(extrasBefore_mono rf ht).trans hr.le,(extrasBefore_mono cf ht).trans hc.le,hw,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hil : i < N := lt_of_lt_of_le
      (List.mem_range.mp (hp.1.1.mem_iff.mp (List.mem_append_left _ hi))) ht
    let j : Fin N := ⟨i,hil⟩
    have ho := (open_row_iff hp j).mp hi
    exact fresh_from_partner (hg j) (Finset.mem_filter.mp ho).2.2
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hil : i < N := lt_of_lt_of_le
      (List.mem_range.mp (hp.1.2.mem_iff.mp (List.mem_append_left _ hi))) ht
    let j : Fin N := ⟨i,hil⟩
    have ho := (open_col_iff hp j).mp hi
    have hh : compatible cf rf j.val (π.symm j).val := by
      simpa using compatible_symm.mp (hg (π.symm j))
    exact fresh_from_partner hh (Finset.mem_filter.mp ho).2.2

private theorem all_good_edges {N : ℕ} {π : Equiv.Perm (Fin N)} {rf cf : ℕ → Bool}
    {t : ℕ} {s : Frame} (hm : HostMarks π rf cf) (hp : PrefixOf π t s) :
    GoodEdges rf cf s := by
  intro r c he
  obtain ⟨i,rfl,rfl⟩ := ((hp.2 r c).mp he).2.2
  exact hm.2.2 i

private theorem run_snoc (xs : List Letter) (e : Letter) :
    run empty 0 (xs++[e]) = (run empty 0 xs).bind (fun s => step s xs.length e) := by
  rw [run_append]
  cases hu : run empty 0 xs with
  | none => rfl
  | some s =>
    simp only [Option.bind_some,Nat.zero_add,run]
    cases step s xs.length e <;> rfl

private theorem suffix_iff {n : ℕ} (π : Equiv.Perm (Fin (2*n+3))) (rf cf : ℕ → Bool)
    (ys xs : List Letter) (s : Frame)
    (code : Encodes π (xs++ys)) (initial : run empty 0 xs = some s) (good : GoodEdges rf cf s) :
    fixedAccept rf cf xs.length (markFrame rf cf xs.length s) (oddAt xs.length) ys ↔
      HostMarks π rf cf := by
  induction ys generalizing xs s with
  | nil =>
    have len : xs.length = 2*n+3 := by simpa using code.1
    obtain ⟨edges,closed,registered⟩ := code.2
    have complete : run empty 0 xs = some ⟨[],[],edges⟩ := by
      simpa [Complete] using closed
    have he : s = ⟨[],[],edges⟩ := Option.some.inj (initial.symm.trans complete)
    subst s
    constructor
    · rintro ⟨hm,_⟩
      have h1 := congrArg Mark.usedRows hm
      have h2 := congrArg Mark.usedCols hm
      exact ⟨by simpa [markFrame,finalMark,len] using h1,
        by simpa [markFrame,finalMark,len] using h2,fun i => good _ _ (registered i)⟩
    · rintro ⟨hr,hc,_⟩
      refine ⟨?_,?_⟩
      · simp [markFrame,finalMark,len,hr,hc]
      · have parity : (2*n+3)%2=1 := by omega
        simp [oddAt,len,parity]
  | cons e es ih =>
    let pre := xs++[e]
    have whole : Encodes π (pre++es) := by simpa [pre,List.append_assoc] using code
    obtain ⟨u,arrived,valid⟩ := prefix_of_encoding whole
    have he : step s xs.length e = some u := by
      have hh : run empty 0 (xs++[e]) = some u := arrived
      simpa only [run_snoc,initial,Option.bind_some] using hh
    obtain ⟨hr,hw⟩ := step_raw he
    have len : pre.length = xs.length+1 := by simp [pre]
    have short : pre.length ≤ 2*n+3 := by
      have hl := whole.1
      simp only [List.length_append] at hl
      omega
    constructor
    · rintro ⟨d,hs,tail⟩
      obtain ⟨gu,_,hd⟩ := (aligned_step good hr).mp hs
      subst d
      apply (ih pre u whole arrived gu).mp
      simpa only [len,oddAt_next] using tail
    · intro hm
      have ge := all_good_edges hm valid
      have go := all_good_open hm valid short hw
      have gu : GoodOpen rf cf (xs.length+1) u := by simpa only [len] using go
      refine ⟨markFrame rf cf (xs.length+1) u,(aligned_step good hr).mpr ⟨ge,gu,rfl⟩,?_⟩
      simpa only [len,oddAt_next] using (ih pre u whole arrived ge).mpr hm

/-- On a coded host permutation, accepting an uncolored word is exactly
containment of the consecutive decreasing-pair pattern. -/
theorem recognized_iff_containsPairs {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    {word : List Letter} (code : Encodes π word) :
    Recognized word ↔ ContainsPairs n π := by
  rw [containsPairs_iff_matchedEmbeddings,matched_iff_hostMarks]
  have hg (rf cf : ℕ → Bool) : GoodEdges rf cf empty := by simp [GoodEdges,empty]
  have step0 (rf cf : ℕ → Bool) :
      fixedAccept rf cf 0 start true word ↔ HostMarks π rf cf := by
    simpa [markFrame,empty,start,oddAt] using
      suffix_iff π rf cf word [] empty (by simpa using code) rfl (hg rf cf)
  change acceptsFrom start true word ↔ _
  rw [accepts_iff_flags word 0]
  exact exists_congr fun rf => exists_congr fun cf => step0 rf cf

end OeisA271648.Marked

/- Source module SourceCount. -/

namespace OeisA271648

/-- The source counts host permutations, and the deterministic scanner counts
each such host through its unique uncolored event word. -/
theorem countHosts_eq_countWords (n : ℕ) :
    countHosts n = Scanner.countWords (2*n+3) := by
  apply Coding.countHosts_eq_countWords n
  · intro π h t
    simpa [Coding.openCols,Coding.openRows,forwardCut] using both_cut_widths h t
  · intro word h
    exact Coding.recognized_complete h
  · intro π word code
    exact (Marked.recognized_iff_containsPairs code).symm

end OeisA271648

/- Source module TransferData. -/

namespace OeisA271648.Transfer

/-- Event multiplicities in the reachable deterministic transfer graph. -/
def rows : Array (Array (Nat × Nat)) := #[
  #[(1,1),(2,1)],
  #[(3,1),(4,1)],
  #[(5,1),(6,1),(7,1),(8,1),(9,1)],
  #[(10,1),(11,1)],
  #[(12,1),(13,1),(14,1),(15,1),(16,1)],
  #[(12,1),(16,1),(17,1),(18,1),(19,1)],
  #[(20,1),(21,1),(22,1),(23,1),(24,1),(25,4),(26,1)],
  #[(12,1),(14,1),(16,1),(19,1),(27,1)],
  #[(12,1),(15,1),(16,1),(18,1),(28,1)],
  #[(16,1),(29,1)],
  #[(30,1)],
  #[(3,1),(31,1),(32,1),(33,1),(34,1)],
  #[(3,1),(31,1),(35,1),(36,1),(37,1)],
  #[(38,1),(39,1),(40,1),(41,1),(42,1),(43,4),(44,1)],
  #[(3,1),(31,1),(33,1),(37,1),(45,1)],
  #[(3,1),(31,1),(34,1),(36,1),(46,1)],
  #[(3,1),(47,1)],
  #[(43,1),(48,1),(49,1),(50,1),(51,1),(52,1),(53,1),(54,1),(55,1),(56,1)],
  #[(3,1),(36,1),(57,1),(58,1),(59,1)],
  #[(3,1),(37,1),(60,1),(61,1),(62,1)],
  #[(38,1),(43,4),(63,1),(64,2),(65,2)],
  #[(66,1),(67,1),(68,1),(69,1),(70,1),(71,1),(72,4),(73,2),(74,1),(75,2),(76,1),(77,1)],
  #[(38,1),(40,1),(41,1),(43,4),(65,2),(78,1)],
  #[(41,1),(43,2),(56,2),(79,1),(80,1),(81,1),(82,2)],
  #[(38,1),(42,1),(43,4),(44,1),(64,2),(83,1)],
  #[(3,1),(36,1),(37,1),(43,1),(84,1)],
  #[(43,2),(44,1),(54,2),(85,1),(86,1),(87,2),(88,1)],
  #[(43,2),(44,1),(51,1),(54,2),(85,1),(88,1),(89,1),(90,1)],
  #[(41,1),(43,2),(55,1),(56,2),(79,1),(81,1),(91,1),(92,1)],
  #[(9,1),(93,1),(94,1),(95,1),(96,1)],
  #[(10,1)],
  #[(10,1),(97,1),(98,1)],
  #[(99,4)],
  #[(10,1),(98,1)],
  #[(10,1),(97,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1)],
  #[(10,1),(11,1),(97,1),(103,1),(104,1)],
  #[(10,1),(11,1),(98,1),(105,1),(106,1)],
  #[(99,4),(107,2),(108,2)],
  #[(109,9)],
  #[(99,4),(108,2)],
  #[(97,2),(99,2),(100,1),(108,2)],
  #[(99,4),(107,2)],
  #[(10,1),(97,1),(98,1),(99,1),(110,1)],
  #[(98,2),(99,2),(101,1),(107,2)],
  #[(98,2),(99,2),(101,1)],
  #[(97,2),(99,2),(100,1)],
  #[(12,1),(13,1),(14,1),(15,1),(16,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1),(107,1),(108,1)],
  #[(100,2),(101,2),(109,4),(111,1),(112,1),(113,1)],
  #[(97,1),(100,1),(102,1),(103,1),(104,1),(114,1),(115,1),(116,1),(117,1),(118,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1),(108,1)],
  #[(98,1),(101,1),(102,1),(105,1),(106,1),(119,1),(120,1),(121,1),(122,1),(123,1)],
  #[(10,1),(11,2),(124,1),(125,1)],
  #[(10,1),(11,1),(98,1),(105,1),(106,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1),(107,1)],
  #[(10,1),(11,1),(97,1),(103,1),(104,1)],
  #[(15,1),(16,1),(103,1),(126,1),(127,1)],
  #[(12,1),(13,1),(14,1),(128,1),(129,1),(130,1),(131,1),(132,1),(133,2)],
  #[(12,1),(13,1),(14,1),(15,1),(16,1)],
  #[(14,1),(16,1),(105,1),(134,1),(135,1)],
  #[(12,1),(13,1),(15,1),(136,1),(137,1),(138,1),(139,1),(140,2),(141,1)],
  #[(12,1),(13,1),(14,1),(15,1),(16,1)],
  #[(107,2),(108,2),(109,1),(142,2),(143,2),(144,4)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,9),(149,3),(150,3)],
  #[(151,16)],
  #[(109,9),(150,3)],
  #[(100,3),(109,6),(111,1),(150,3)],
  #[(107,6),(109,3),(142,2),(150,3)],
  #[(109,9),(149,3)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(97,2),(99,2),(100,1),(107,1),(108,2),(109,1),(152,1)],
  #[(101,3),(109,6),(112,1),(149,3)],
  #[(98,2),(99,2),(101,1),(107,2),(108,1),(109,1),(152,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1),(107,1),(108,1),(109,1),(152,1)],
  #[(108,6),(109,3),(143,2),(149,3)],
  #[(108,6),(109,3),(143,2)],
  #[(97,2),(99,2),(100,1),(107,1),(108,2)],
  #[(100,1),(108,4),(109,2),(111,1),(143,2),(153,2)],
  #[(97,2),(100,1),(103,2),(104,2),(114,1),(115,1),(116,1)],
  #[(97,1),(98,1),(99,1),(101,1),(102,1),(108,1),(110,1),(147,1),(148,1),(154,1)],
  #[(107,6),(109,3),(142,2)],
  #[(11,1),(103,1),(104,1),(105,1),(106,1),(155,1),(156,1),(157,1),(158,1),(159,1)],
  #[(98,2),(99,2),(101,1),(107,2),(108,1)],
  #[(101,1),(107,4),(109,2),(112,1),(142,2),(160,2)],
  #[(97,1),(98,1),(99,1),(100,1),(102,1),(107,1),(110,1),(145,1),(146,1),(161,1)],
  #[(98,2),(101,1),(105,2),(106,2),(119,1),(120,1),(122,1)],
  #[(101,3),(109,6),(112,1)],
  #[(98,2),(99,2),(101,1),(108,1)],
  #[(100,3),(109,6),(111,1)],
  #[(97,2),(99,2),(100,1),(107,1)],
  #[(12,1),(16,1),(17,1),(18,1),(19,1)],
  #[(20,1),(21,1),(22,1),(23,1),(24,1),(25,4),(26,1)],
  #[(12,1),(14,1),(16,1),(19,1),(27,1)],
  #[(12,1),(15,1),(16,1),(18,1),(28,1)],
  #[(30,1),(162,1),(163,1)],
  #[(30,1),(164,1),(165,1)],
  #[(166,1)],
  #[(162,2),(163,2),(167,1),(168,1),(169,1)],
  #[(164,2),(165,2),(170,1),(171,1),(172,1)],
  #[(30,2),(173,1),(174,1)],
  #[(3,1),(34,1),(162,1),(175,1),(176,1)],
  #[(31,1),(32,1),(33,1),(177,1),(178,1),(179,1),(180,1),(181,1),(182,2)],
  #[(3,1),(33,1),(164,1),(183,1),(184,1)],
  #[(31,1),(32,1),(34,1),(185,1),(186,1),(187,1),(188,1),(189,2),(190,1)],
  #[(166,2),(191,1),(192,1)],
  #[(166,2),(193,1),(194,1)],
  #[(195,1)],
  #[(30,1),(162,1),(163,1),(164,1),(165,1),(196,1),(197,1),(198,1),(199,1),(200,1)],
  #[(167,3),(168,3),(169,3),(201,1),(202,1),(203,1),(204,1)],
  #[(170,3),(171,3),(172,3),(205,1),(206,1),(207,1),(208,1)],
  #[(162,1),(163,1),(164,1),(165,1),(173,1),(209,1),(210,1),(211,1),(212,1)],
  #[(167,1),(181,2),(182,4),(213,1),(214,2)],
  #[(177,2),(178,2),(179,2),(180,2),(215,1),(216,1),(217,1),(218,1),(219,1),(220,1),(221,2),(222,1)],
  #[(162,2),(169,1),(175,2),(176,2),(223,1),(224,1),(225,1)],
  #[(31,1),(32,1),(33,1),(226,1),(227,1),(228,1),(229,1),(230,1),(231,2)],
  #[(3,1),(34,1),(173,1),(232,1),(233,1)],
  #[(170,1),(187,2),(189,4),(234,1),(235,2)],
  #[(185,2),(186,2),(188,2),(190,2),(236,1),(237,1),(238,1),(239,1),(240,2),(241,1),(242,1),(243,1)],
  #[(31,1),(32,1),(34,1),(231,2),(244,1),(245,1),(246,1),(247,1),(248,1)],
  #[(164,2),(172,1),(183,2),(184,2),(249,1),(250,1),(251,1)],
  #[(3,1),(33,1),(173,1),(252,1),(253,1)],
  #[(3,1),(36,1),(37,1),(173,1),(254,1)],
  #[(31,1),(43,2),(231,1),(255,1),(256,1),(257,1),(258,1),(259,1),(260,1)],
  #[(31,1),(36,1),(46,1),(180,1),(182,1),(261,1),(262,1),(263,1),(264,1),(265,1)],
  #[(3,1),(47,1),(176,1),(266,1),(267,1)],
  #[(43,2),(44,1),(177,1),(182,2),(268,1),(269,2),(270,1)],
  #[(38,1),(39,1),(40,1),(41,1),(271,1),(272,1),(273,1),(274,1),(275,1),(276,1),(277,4),(278,2),(279,1)],
  #[(31,1),(33,1),(45,1),(177,1),(179,1),(180,1),(182,2),(270,1),(280,1)],
  #[(31,1),(35,1),(36,1),(180,1),(182,1),(261,1),(263,1),(265,1),(281,1),(282,1)],
  #[(42,1),(43,2),(177,1),(181,1),(182,2),(269,2),(283,1)],
  #[(3,1),(37,1),(176,1),(182,1),(284,1)],
  #[(31,1),(37,1),(45,1),(189,1),(190,1),(285,1),(286,1),(287,1),(288,1),(289,1)],
  #[(3,1),(47,1),(184,1),(290,1),(291,1)],
  #[(41,1),(43,2),(185,1),(189,2),(292,1),(293,1),(294,2)],
  #[(38,1),(39,1),(42,1),(44,1),(295,1),(296,1),(297,1),(298,1),(299,1),(300,4),(301,1),(302,2),(303,1)],
  #[(40,1),(43,2),(185,1),(187,1),(189,2),(294,2),(304,1)],
  #[(31,1),(34,1),(46,1),(185,1),(188,1),(189,2),(190,1),(293,1),(305,1)],
  #[(3,1),(36,1),(184,1),(189,1),(306,1)],
  #[(31,1),(35,1),(37,1),(189,1),(190,1),(285,1),(288,1),(289,1),(307,1),(308,1)],
  #[(191,3),(192,3),(309,1),(310,1),(311,1)],
  #[(193,3),(194,3),(312,1),(313,1),(314,1)],
  #[(166,4),(315,1),(316,1)],
  #[(162,2),(169,1),(191,1),(199,2),(200,2),(317,1),(318,1)],
  #[(163,2),(167,1),(168,1),(196,2),(197,2),(198,2),(319,1),(320,1),(321,1),(322,1),(323,1),(324,2)],
  #[(164,2),(172,1),(193,1),(198,2),(200,2),(325,1),(326,1)],
  #[(165,2),(170,1),(171,1),(196,2),(197,2),(199,2),(327,1),(328,1),(329,1),(330,1),(331,2),(332,1)],
  #[(195,3),(333,1),(334,1)],
  #[(195,3),(335,1),(336,1)],
  #[(337,1)],
  #[(166,4),(191,2),(192,2),(193,2),(194,2),(338,1),(339,1),(340,1),(341,1),(342,1)],
  #[(162,2),(163,2),(166,1),(343,1),(344,1),(345,1)],
  #[(30,1),(162,1),(163,1),(173,1),(174,1),(182,1),(346,1),(347,1),(348,1),(349,1)],
  #[(31,1),(180,1),(182,1),(189,1),(190,1),(196,1),(200,1),(350,1),(351,1),(352,1)],
  #[(32,1),(177,1),(178,1),(181,1),(185,1),(186,1),(187,1),(353,1),(354,1),(355,1),(356,1),(357,1),(358,4),(359,1)],
  #[(33,1),(164,1),(179,1),(182,1),(183,1),(196,1),(198,1),(200,1),(352,1),(360,1)],
  #[(34,1),(162,1),(175,1),(188,1),(189,1),(196,1),(199,1),(200,1),(351,1),(361,1)],
  #[(3,1),(176,1),(184,1),(200,1),(362,1)],
  #[(164,2),(165,2),(166,1),(363,1),(364,1),(365,1)],
  #[(30,1),(164,1),(165,1),(173,1),(174,1),(189,1),(366,1),(367,1),(368,1),(369,1)],
  #[(10,1),(97,1)],
  #[(99,2)],
  #[(10,1),(98,1)],
  #[(99,2)],
  #[(99,1)],
  #[(99,4),(107,2)],
  #[(109,3)],
  #[(97,2),(100,1)],
  #[(99,4),(108,2)],
  #[(109,3)],
  #[(98,2),(101,1)],
  #[(10,1),(97,1),(98,1)],
  #[(99,3)],
  #[(97,2),(99,1),(100,1)],
  #[(10,1),(11,1),(97,1),(103,1),(104,1)],
  #[(99,4),(107,2),(108,1)],
  #[(109,6)],
  #[(99,2),(108,1)],
  #[(97,2),(99,1),(100,1),(108,1)],
  #[(99,4),(107,2)],
  #[(10,1),(97,1),(98,1),(99,1),(110,1)],
  #[(98,2),(99,1),(101,1)],
  #[(10,1),(11,1),(98,1),(105,1),(106,1)],
  #[(99,4),(107,1),(108,2)],
  #[(109,6)],
  #[(99,4),(108,2)],
  #[(99,2),(107,1)],
  #[(10,1),(97,1),(98,1),(99,1),(110,1)],
  #[(98,2),(99,1),(101,1),(107,1)],
  #[(99,2),(107,1)],
  #[(109,2)],
  #[(99,2),(108,1)],
  #[(109,2)],
  #[(109,1)],
  #[(99,3),(107,1),(108,1)],
  #[(109,4)],
  #[(99,2),(108,1)],
  #[(99,2),(107,1)],
  #[(10,1),(97,1),(98,1),(99,1),(110,1)],
  #[(109,9),(149,3)],
  #[(151,4)],
  #[(100,3),(111,1)],
  #[(107,6),(142,2)],
  #[(109,9),(150,3)],
  #[(151,4)],
  #[(101,3),(112,1)],
  #[(108,6),(143,2)],
  #[(99,4),(107,2),(108,2)],
  #[(109,5)],
  #[(97,2),(99,2),(100,1)],
  #[(98,2),(99,2),(101,1)],
  #[(107,6),(109,1),(142,2)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(109,9),(149,3),(150,1)],
  #[(151,8)],
  #[(109,3),(150,1)],
  #[(100,3),(109,2),(111,1),(150,1)],
  #[(107,6),(109,1),(142,2),(150,1)],
  #[(109,9),(149,3)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(97,2),(99,2),(100,1),(107,1),(108,2),(109,1),(152,1)],
  #[(97,2),(99,2),(100,1),(107,1)],
  #[(100,3),(109,2),(111,1)],
  #[(97,2),(100,1),(103,2),(104,2),(114,1),(115,1),(116,1)],
  #[(99,4),(107,2),(108,2)],
  #[(109,7)],
  #[(99,3),(108,1)],
  #[(97,2),(99,2),(100,1),(108,1)],
  #[(98,2),(99,2),(101,1),(107,2)],
  #[(10,1),(97,1),(98,1),(99,1),(110,1)],
  #[(97,2),(99,2),(100,1)],
  #[(10,1),(11,1),(97,1),(103,1),(104,1)],
  #[(108,6),(109,1),(143,2)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,9),(149,1),(150,3)],
  #[(151,8)],
  #[(109,9),(150,3)],
  #[(109,3),(149,1)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(101,3),(109,2),(112,1),(149,1)],
  #[(98,2),(99,2),(101,1),(107,2),(108,1),(109,1),(152,1)],
  #[(108,6),(109,1),(143,2),(149,1)],
  #[(99,4),(107,2),(108,2)],
  #[(109,7)],
  #[(97,2),(99,2),(100,1),(108,2)],
  #[(99,3),(107,1)],
  #[(98,2),(99,2),(101,1),(107,1)],
  #[(98,2),(99,2),(101,1),(108,1)],
  #[(101,3),(109,2),(112,1)],
  #[(98,2),(101,1),(105,2),(106,2),(119,1),(120,1),(122,1)],
  #[(98,2),(99,2),(101,1)],
  #[(10,1),(11,1),(98,1),(105,1),(106,1)],
  #[(97,1),(98,1),(99,1),(100,1),(101,1),(102,1)],
  #[(99,4),(107,2),(108,2)],
  #[(109,8)],
  #[(99,4),(108,1)],
  #[(97,2),(99,2),(100,1),(108,2)],
  #[(99,4),(107,1)],
  #[(98,2),(99,2),(101,1),(107,2)],
  #[(97,2),(99,2),(100,1),(107,1),(108,1)],
  #[(100,3),(109,4),(111,1)],
  #[(97,2),(100,1),(103,2),(104,2),(114,1),(115,1),(116,1)],
  #[(97,2),(99,2),(100,1),(107,1)],
  #[(10,1),(11,1),(97,1),(103,1),(104,1)],
  #[(15,1),(16,1),(103,1),(126,1),(127,1)],
  #[(12,1),(13,1),(14,1),(128,1),(129,1),(130,1),(131,1),(132,1),(133,2)],
  #[(107,4),(108,1),(109,1),(142,2),(143,1),(144,2)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,9),(149,3),(150,2)],
  #[(151,12)],
  #[(109,6),(150,2)],
  #[(100,3),(109,4),(111,1),(150,2)],
  #[(107,6),(109,2),(142,2),(150,2)],
  #[(109,9),(149,3)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(97,2),(99,2),(100,1),(107,1),(108,2),(109,1),(152,1)],
  #[(108,3),(109,6),(143,1),(149,3)],
  #[(108,3),(109,3),(143,1)],
  #[(100,2),(108,2),(109,2),(111,1),(143,1),(153,1)],
  #[(97,1),(98,1),(99,1),(101,1),(102,1),(108,1),(110,1),(147,1),(148,1),(154,1)],
  #[(107,6),(109,2),(142,2)],
  #[(11,1),(103,1),(104,1),(105,1),(106,1),(155,1),(156,1),(157,1),(158,1),(159,1)],
  #[(98,2),(99,2),(101,1),(107,1),(108,1)],
  #[(101,3),(109,4),(112,1)],
  #[(98,2),(99,2),(101,1),(108,1)],
  #[(98,2),(101,1),(105,2),(106,2),(119,1),(120,1),(122,1)],
  #[(10,1),(11,1),(98,1),(105,1),(106,1)],
  #[(14,1),(16,1),(105,1),(134,1),(135,1)],
  #[(12,1),(13,1),(15,1),(136,1),(137,1),(138,1),(139,1),(140,2),(141,1)],
  #[(107,1),(108,4),(109,1),(142,1),(143,2),(144,2)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,9),(149,2),(150,3)],
  #[(151,12)],
  #[(109,9),(150,3)],
  #[(107,3),(109,6),(142,1),(150,3)],
  #[(109,6),(149,2)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(101,3),(109,4),(112,1),(149,2)],
  #[(98,2),(99,2),(101,1),(107,2),(108,1),(109,1),(152,1)],
  #[(108,6),(109,2),(143,2),(149,2)],
  #[(108,6),(109,2),(143,2)],
  #[(107,3),(109,3),(142,1)],
  #[(11,1),(103,1),(104,1),(105,1),(106,1),(155,1),(156,1),(157,1),(158,1),(159,1)],
  #[(101,2),(107,2),(109,2),(112,1),(142,1),(160,1)],
  #[(97,1),(98,1),(99,1),(100,1),(102,1),(107,1),(110,1),(145,1),(146,1),(161,1)],
  #[(109,6),(149,2)],
  #[(151,3)],
  #[(107,3),(142,1)],
  #[(109,6),(150,2)],
  #[(151,3)],
  #[(108,3),(143,1)],
  #[(99,3),(107,1),(108,1)],
  #[(109,3)],
  #[(107,3),(109,1),(142,1)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(109,7),(149,2),(150,1)],
  #[(151,6)],
  #[(109,3),(150,1)],
  #[(107,3),(109,2),(142,1),(150,1)],
  #[(109,6),(149,2)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(108,3),(109,1),(143,1)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,7),(149,1),(150,2)],
  #[(151,6)],
  #[(109,6),(150,2)],
  #[(109,3),(149,1)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(108,3),(109,2),(143,1),(149,1)],
  #[(109,3),(149,1)],
  #[(151,2)],
  #[(109,3),(150,1)],
  #[(151,2)],
  #[(151,1)],
  #[(109,5),(149,1),(150,1)],
  #[(151,4)],
  #[(109,3),(150,1)],
  #[(109,3),(149,1)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(99,4),(107,2),(108,1)],
  #[(109,4)],
  #[(97,2),(99,1),(100,1)],
  #[(99,4),(107,2),(108,1)],
  #[(109,5)],
  #[(97,2),(99,1),(100,1),(108,1)],
  #[(99,3),(107,1)],
  #[(107,2),(108,2),(109,1),(142,1),(143,1),(144,1)],
  #[(97,2),(99,2),(100,1),(107,1),(110,2),(145,1),(146,1)],
  #[(98,2),(99,2),(101,1),(108,1),(110,2),(147,1),(148,1)],
  #[(109,8),(149,2),(150,2)],
  #[(151,9)],
  #[(109,6),(150,2)],
  #[(107,3),(109,4),(142,1),(150,2)],
  #[(109,6),(149,2)],
  #[(99,4),(107,2),(108,2),(109,1),(152,1)],
  #[(108,3),(109,4),(143,1),(149,2)],
  #[(108,3),(109,2),(143,1)],
  #[(107,3),(109,2),(142,1)],
  #[(11,1),(103,1),(104,1),(105,1),(106,1),(155,1),(156,1),(157,1),(158,1),(159,1)],
  #[(99,4),(107,1),(108,2)],
  #[(109,4)],
  #[(98,2),(99,1),(101,1)],
  #[(99,4),(107,1),(108,2)],
  #[(109,5)],
  #[(99,3),(108,1)],
  #[(98,2),(99,1),(101,1),(107,1)]
]

/-- Counts of accepted continuations of lengths zero through seven. -/
def initialLayers : Array (Array Int) := #[
  #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,1,0,1,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,2,4,0,0,0,0,0,0,0,1,4,4,4,4,4,2,4,4,4,4,0,4,4,4,4,4,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,2,2,3,4,4,4,4,0,0,0,4,0,0,3,4,0,4,4,4,4,0,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,0,4,4,4,4,0,0,0,4,0,4,0,0,0,0,0,2,4,4,0,4,4,4,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[6,0,0,5,18,18,36,18,18,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,0,3,3,11,15,15,0,0,0,6,0,9,6,6,6,18,11,11,31,11,31,17,15,11,15,18,36,18,18,36,18,0,18,18,0,0,0,6,0,0,0,6,6,6,11,0,0,6,6,30,21,0,36,6,6,21,30,6,6,6,6,18,36,18,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,0,0,0,0,6,0,0,6,5,0,6,15,0,0,0,6,0,9,6,15,0,0,0,0,9,6,0,0,0,0,0,0,0,0,0,9,0,0,6,0,0,0,6,0,0,0,6,6,0,18,0,0,0,6,0,0,0,6,6,6,30,0,0,0,6,6,9,6,15,0,18,0,0,0,0,0,6,6,0,0,0,6,0,6,6,6,30,6,15,11,0,0,0,6,0,6,6,6,30,6,15,18,36,0,18,18,0,0,0,6,0,0,0,6,0,0,6,21,0,36,6,6,6,30,15,18,36,0,18,18,0,0,0,0,0,0,6,6,0,0,0,36,6,21,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,6,0,0,18,18,0,0,0,0,0,0,0,0,0,36,0,0,6,0,0,0,6],
  #[0,23,96,0,0,0,0,0,0,0,1,16,51,48,34,34,23,162,92,92,108,47,78,138,78,80,138,113,113,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,0,12,12,7,32,32,32,32,0,0,0,16,24,24,23,72,24,96,38,34,72,24,38,96,34,51,44,104,92,96,24,56,124,72,80,104,92,96,24,72,56,80,124,0,0,0,48,0,48,0,0,0,0,0,12,24,80,0,48,48,80,12,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[119,0,0,17,190,420,907,313,313,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,0,5,5,39,85,85,0,0,0,20,0,25,20,20,20,190,39,119,351,39,351,128,85,39,85,285,665,190,285,665,190,0,100,100,0,0,0,60,0,0,0,20,60,20,39,0,0,20,60,340,115,0,400,20,60,115,340,60,20,60,20,420,907,313,313,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0,0,0,0,20,0,0,20,9,0,20,85,0,0,0,20,0,25,20,85,0,0,0,0,25,20,0,0,0,0,0,0,0,0,0,25,0,0,60,0,0,0,60,0,0,0,20,20,0,100,0,0,0,60,0,0,0,20,20,60,340,0,0,0,20,20,25,20,85,0,100,0,0,0,0,0,60,20,0,0,0,20,0,20,20,60,340,20,85,39,0,0,0,20,0,20,20,60,340,20,85,285,665,0,100,100,0,0,0,60,0,0,0,20,0,0,60,115,0,400,20,60,20,340,85,285,665,0,100,100,0,0,0,0,0,0,60,20,0,0,0,400,60,115,0,0,0,0,0,0,0,0,0,100,0,0,0,0,0,0,0,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,20,0,0,100,100,0,0,0,0,0,0,0,0,0,400,0,0,20,0,0,0,20],
  #[0,207,2072,0,0,0,0,0,0,0,1,36,235,140,136,136,207,1261,1242,1242,500,239,320,890,320,612,890,719,719,2072,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,30,30,11,132,84,132,84,0,0,0,36,120,120,59,300,120,660,104,136,300,120,104,660,136,235,124,684,1242,420,120,204,798,300,612,684,1242,420,120,300,204,612,798,0,0,0,180,0,180,0,0,0,0,0,30,60,324,0,180,180,612,30,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[2279,0,0,37,854,4187,5607,2539,2539,2279,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,13,0,7,7,83,259,259,0,0,0,42,0,49,42,42,42,854,83,419,1583,83,1583,432,259,83,259,2401,3577,854,2401,3577,854,0,294,294,0,0,0,210,0,0,0,42,210,42,83,0,0,42,210,1554,329,0,1764,42,210,329,1554,210,42,210,42,4187,5607,2539,2539,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,42,0,0,42,13,0,42,259,0,0,0,42,0,49,42,259,0,0,0,0,49,42,0,0,0,0,0,0,0,0,0,49,0,0,210,0,0,0,210,0,0,0,42,42,0,294,0,0,0,210,0,0,0,42,42,210,1554,0,0,0,42,42,49,42,259,0,294,0,0,0,0,0,210,42,0,0,0,42,0,42,42,210,1554,42,259,83,0,0,0,42,0,42,42,210,1554,42,259,2401,3577,0,294,294,0,0,0,210,0,0,0,42,0,0,210,329,0,1764,42,210,42,1554,259,2401,3577,0,294,294,0,0,0,0,0,0,210,42,0,0,0,1764,210,329,0,0,0,0,0,0,0,0,0,294,0,0,0,0,0,0,0,294,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,42,0,0,294,294,0,0,0,0,0,0,0,0,0,1764,0,0,42,0,0,0,42]
]

/-- Forward differences of lengths seven, nine, ... at the length-seven base. -/
def jets : Array (Array Int) := #[
  #[2279,0,0,37,854,4187,5607,2539,2539,2279,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,13,0,7,7,83,259,259,0,0,0,42,0,49,42,42,42,854,83,419,1583,83,1583,432,259,83,259,2401,3577,854,2401,3577,854,0,294,294,0,0,0,210,0,0,0,42,210,42,83,0,0,42,210,1554,329,0,1764,42,210,329,1554,210,42,210,42,4187,5607,2539,2539,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0,0,42,0,0,42,13,0,42,259,0,0,0,42,0,49,42,259,0,0,0,0,49,42,0,0,0,0,0,0,0,0,0,49,0,0,210,0,0,0,210,0,0,0,42,42,0,294,0,0,0,210,0,0,0,42,42,210,1554,0,0,0,42,42,49,42,259,0,294,0,0,0,0,0,210,42,0,0,0,42,0,42,42,210,1554,42,259,83,0,0,0,42,0,42,42,210,1554,42,259,2401,3577,0,294,294,0,0,0,210,0,0,0,42,0,0,210,329,0,1764,42,210,42,1554,259,2401,3577,0,294,294,0,0,0,0,0,0,210,42,0,0,0,1764,210,329,0,0,0,0,0,0,0,0,0,294,0,0,0,0,0,0,0,294,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,42,0,0,294,294,0,0,0,0,0,0,0,0,0,1764,0,0,42,0,0,0,42],
  #[15763,0,0,28,1684,16444,13804,9078,9078,15763,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,2,2,60,326,326,0,0,0,30,0,32,30,30,30,1684,60,588,3152,60,3152,592,326,60,326,8840,8024,1684,8840,8024,1684,0,354,354,0,0,0,294,0,0,0,30,294,30,60,0,0,30,294,3126,382,0,3420,30,294,382,3126,294,30,294,30,16444,13804,9078,9078,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,0,30,0,0,30,4,0,30,326,0,0,0,30,0,32,30,326,0,0,0,0,32,30,0,0,0,0,0,0,0,0,0,32,0,0,294,0,0,0,294,0,0,0,30,30,0,354,0,0,0,294,0,0,0,30,30,294,3126,0,0,0,30,30,32,30,326,0,354,0,0,0,0,0,294,30,0,0,0,30,0,30,30,294,3126,30,326,60,0,0,0,30,0,30,30,294,3126,30,326,8840,8024,0,354,354,0,0,0,294,0,0,0,30,0,0,294,382,0,3420,30,294,30,3126,326,8840,8024,0,354,354,0,0,0,0,0,0,294,30,0,0,0,3420,294,382,0,0,0,0,0,0,0,0,0,354,0,0,0,0,0,0,0,354,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,30,0,0,354,354,0,0,0,0,0,0,0,0,0,3420,0,0,30,0,0,0,30],
  #[50116,0,0,8,1740,32164,16688,16956,16956,50116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,200,200,0,0,0,8,0,8,8,8,8,1740,16,384,3312,16,3312,384,200,16,200,16780,9096,1740,16780,9096,1740,0,208,208,0,0,0,192,0,0,0,8,192,8,16,0,0,8,192,3304,216,0,3496,8,192,216,3304,192,8,192,8,32164,16688,16956,16956,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,8,0,0,8,200,0,0,0,8,0,8,8,200,0,0,0,0,8,8,0,0,0,0,0,0,0,0,0,8,0,0,192,0,0,0,192,0,0,0,8,8,0,208,0,0,0,192,0,0,0,8,8,192,3304,0,0,0,8,8,8,8,200,0,208,0,0,0,0,0,192,8,0,0,0,8,0,8,8,192,3304,8,200,16,0,0,0,8,0,8,8,192,3304,8,200,16780,9096,0,208,208,0,0,0,192,0,0,0,8,0,0,192,216,0,3496,8,192,8,3304,200,16780,9096,0,208,208,0,0,0,0,0,0,192,8,0,0,0,3496,192,216,0,0,0,0,0,0,0,0,0,208,0,0,0,0,0,0,0,208,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,8,0,0,208,208,0,0,0,0,0,0,0,0,0,3496,0,0,8,0,0,0,8],
  #[84512,0,0,0,912,33504,9888,17208,17208,84512,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,48,0,0,0,0,0,0,0,0,0,912,0,96,1776,0,1776,96,48,0,48,17160,5136,912,17160,5136,912,0,48,48,0,0,0,48,0,0,0,0,48,0,0,0,0,0,48,1776,48,0,1824,0,48,48,1776,48,0,48,0,33504,9888,17208,17208,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,48,0,0,0,0,0,0,48,0,0,0,48,0,0,0,0,0,48,1776,0,0,0,0,0,0,0,48,0,48,0,0,0,0,0,48,0,0,0,0,0,0,0,0,48,1776,0,48,0,0,0,0,0,0,0,0,48,1776,0,48,17160,5136,0,48,48,0,0,0,48,0,0,0,0,0,0,48,48,0,1824,0,48,0,1776,48,17160,5136,0,48,48,0,0,0,0,0,0,48,0,0,0,0,1824,48,48,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,48,0,0,0,0,0,0,0,0,0,1824,0,0,0,0,0,0,0],
  #[78720,0,0,0,192,17856,2304,9024,9024,78720,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,384,0,384,0,0,0,0,9024,1152,192,9024,1152,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,384,0,0,0,384,0,0,0,0,17856,2304,9024,9024,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,0,0,0,0,0,0,384,0,0,9024,1152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,384,0,9024,1152,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,0,0],
  #[38400,0,0,0,0,3840,0,1920,1920,38400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1920,0,0,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3840,0,1920,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[7680,0,0,0,0,0,0,0,0,7680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
]

/-- One more letter applied to each difference vector. -/
def halfJets : Array (Array Int) := #[
  #[0,891,17151,0,0,0,0,0,0,0,1,64,651,280,358,358,891,4833,7128,7128,1372,671,826,3122,826,2368,3122,2589,2589,17151,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,56,56,15,352,160,352,160,0,0,0,64,336,336,111,784,336,2464,202,358,784,336,202,2464,358,651,244,2512,7128,1120,336,496,2840,784,2368,2512,7128,1120,336,784,496,2368,2840,0,0,0,448,0,448,0,0,0,0,0,56,112,832,0,448,448,2368,56,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1712,64167,0,0,0,0,0,0,0,0,36,744,188,390,390,1712,8348,18902,18902,1544,768,866,4960,866,4132,4960,4286,4286,64167,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,34,34,4,388,100,388,100,0,0,0,36,384,384,68,836,384,4196,130,390,836,384,130,4196,390,744,160,4228,18902,1220,384,484,4610,836,4132,4228,18902,1220,384,836,484,4132,4610,0,0,0,452,0,452,0,0,0,0,0,34,68,868,0,452,452,4132,34,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1748,132880,0,0,0,0,0,0,0,0,8,424,48,216,216,1748,7848,27824,27824,864,432,456,4360,456,3912,4360,3952,3952,132880,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,216,24,216,24,0,0,0,8,216,216,16,448,216,3928,32,216,448,216,32,3928,216,424,40,3936,27824,664,216,240,4152,448,3912,3936,27824,664,216,448,240,3912,4152,0,0,0,232,0,232,0,0,0,0,0,8,16,456,0,232,232,3912,8,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,912,162320,0,0,0,0,0,0,0,0,0,96,0,48,48,912,3840,23256,23256,192,96,96,2016,96,1920,2016,1920,1920,162320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,48,0,0,0,0,0,48,48,0,96,48,1920,0,48,96,48,0,1920,48,96,0,1920,23256,144,48,48,1968,96,1920,1920,23256,144,48,96,48,1920,1968,0,0,0,48,0,48,0,0,0,0,0,0,0,96,0,48,48,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,192,116928,0,0,0,0,0,0,0,0,0,0,0,0,0,192,768,10368,10368,0,0,0,384,0,384,384,384,384,116928,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,384,0,0,0,384,10368,0,0,0,384,0,384,384,10368,0,0,0,0,384,384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,384,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,46080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1920,1920,0,0,0,0,0,0,0,0,0,46080,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1920,0,0,0,0,0,0,0,1920,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,7680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
]

def accepting (i : Fin 370) : Int := if i.val = 10 ∨ i.val = 16 then 1 else 0

end OeisA271648.Transfer

/- Source module ClosureData. -/

namespace OeisA271648.Closure

open OeisA271648.Scanner



def markData : Array Mark := #[
  ⟨0,0,[],[]⟩,
  ⟨0,0,[some (1:Int)],[some (1:Int)]⟩,
  ⟨0,1,[some (0:Int)],[none]⟩,
  ⟨0,1,[some (1:Int)],[none]⟩,
  ⟨0,2,[some (-1:Int),some (1:Int)],[none,none]⟩,
  ⟨0,2,[some (0:Int),some (-1:Int)],[none,none]⟩,
  ⟨0,3,[some (-2:Int),some (0:Int),some (-1:Int)],[none,none,none]⟩,
  ⟨0,3,[some (-1:Int),some (-2:Int),some (1:Int)],[none,none,none]⟩,
  ⟨1,0,[none],[some (0:Int)]⟩,
  ⟨1,0,[none],[some (1:Int)]⟩,
  ⟨1,1,[],[]⟩,
  ⟨1,1,[some (0:Int)],[some (0:Int)]⟩,
  ⟨1,1,[some (0:Int),none],[some (0:Int),none]⟩,
  ⟨1,1,[some (0:Int),none],[none,some (0:Int)]⟩,
  ⟨1,1,[none],[none]⟩,
  ⟨1,1,[none,some (0:Int)],[some (0:Int),none]⟩,
  ⟨1,1,[none,some (0:Int)],[none,some (0:Int)]⟩,
  ⟨1,2,[some (-1:Int)],[none]⟩,
  ⟨1,2,[some (-1:Int),none],[none,none]⟩,
  ⟨1,2,[some (0:Int)],[none]⟩,
  ⟨1,2,[some (0:Int),none],[none,none]⟩,
  ⟨1,2,[none,some (-1:Int)],[none,none]⟩,
  ⟨1,2,[none,some (0:Int)],[none,none]⟩,
  ⟨1,3,[some (-2:Int),some (0:Int)],[none,none]⟩,
  ⟨1,3,[some (-2:Int),some (0:Int),none],[none,none,none]⟩,
  ⟨1,3,[some (-2:Int),none,some (0:Int)],[none,none,none]⟩,
  ⟨1,3,[some (-1:Int),some (-2:Int)],[none,none]⟩,
  ⟨1,3,[some (-1:Int),some (-2:Int),none],[none,none,none]⟩,
  ⟨1,3,[some (-1:Int),none,some (-2:Int)],[none,none,none]⟩,
  ⟨1,3,[none,some (-2:Int),some (0:Int)],[none,none,none]⟩,
  ⟨1,3,[none,some (-1:Int),some (-2:Int)],[none,none,none]⟩,
  ⟨2,0,[none,none],[some (-1:Int),some (1:Int)]⟩,
  ⟨2,0,[none,none],[some (0:Int),some (-1:Int)]⟩,
  ⟨2,1,[none],[some (-1:Int)]⟩,
  ⟨2,1,[none],[some (0:Int)]⟩,
  ⟨2,1,[none,none],[some (-1:Int),none]⟩,
  ⟨2,1,[none,none],[some (0:Int),none]⟩,
  ⟨2,1,[none,none],[none,some (-1:Int)]⟩,
  ⟨2,1,[none,none],[none,some (0:Int)]⟩,
  ⟨2,2,[],[]⟩,
  ⟨2,2,[some (-1:Int)],[some (-1:Int)]⟩,
  ⟨2,2,[some (-1:Int),none],[some (-1:Int),none]⟩,
  ⟨2,2,[some (-1:Int),none],[none,some (-1:Int)]⟩,
  ⟨2,2,[some (-1:Int),none,none],[some (-1:Int),none,none]⟩,
  ⟨2,2,[some (-1:Int),none,none],[none,some (-1:Int),none]⟩,
  ⟨2,2,[some (-1:Int),none,none],[none,none,some (-1:Int)]⟩,
  ⟨2,2,[none],[none]⟩,
  ⟨2,2,[none,some (-1:Int)],[some (-1:Int),none]⟩,
  ⟨2,2,[none,some (-1:Int)],[none,some (-1:Int)]⟩,
  ⟨2,2,[none,some (-1:Int),none],[some (-1:Int),none,none]⟩,
  ⟨2,2,[none,some (-1:Int),none],[none,some (-1:Int),none]⟩,
  ⟨2,2,[none,some (-1:Int),none],[none,none,some (-1:Int)]⟩,
  ⟨2,2,[none,none],[none,none]⟩,
  ⟨2,2,[none,none,some (-1:Int)],[some (-1:Int),none,none]⟩,
  ⟨2,2,[none,none,some (-1:Int)],[none,some (-1:Int),none]⟩,
  ⟨2,2,[none,none,some (-1:Int)],[none,none,some (-1:Int)]⟩,
  ⟨2,3,[some (-2:Int)],[none]⟩,
  ⟨2,3,[some (-2:Int),none],[none,none]⟩,
  ⟨2,3,[some (-2:Int),none,none],[none,none,none]⟩,
  ⟨2,3,[some (-1:Int)],[none]⟩,
  ⟨2,3,[some (-1:Int),none],[none,none]⟩,
  ⟨2,3,[some (-1:Int),none,none],[none,none,none]⟩,
  ⟨2,3,[none,some (-2:Int)],[none,none]⟩,
  ⟨2,3,[none,some (-2:Int),none],[none,none,none]⟩,
  ⟨2,3,[none,some (-1:Int)],[none,none]⟩,
  ⟨2,3,[none,some (-1:Int),none],[none,none,none]⟩,
  ⟨2,3,[none,none,some (-2:Int)],[none,none,none]⟩,
  ⟨2,3,[none,none,some (-1:Int)],[none,none,none]⟩,
  ⟨3,0,[none,none,none],[some (-2:Int),some (0:Int),some (-1:Int)]⟩,
  ⟨3,0,[none,none,none],[some (-1:Int),some (-2:Int),some (1:Int)]⟩,
  ⟨3,1,[none,none],[some (-2:Int),some (0:Int)]⟩,
  ⟨3,1,[none,none],[some (-1:Int),some (-2:Int)]⟩,
  ⟨3,1,[none,none,none],[some (-2:Int),some (0:Int),none]⟩,
  ⟨3,1,[none,none,none],[some (-2:Int),none,some (0:Int)]⟩,
  ⟨3,1,[none,none,none],[some (-1:Int),some (-2:Int),none]⟩,
  ⟨3,1,[none,none,none],[some (-1:Int),none,some (-2:Int)]⟩,
  ⟨3,1,[none,none,none],[none,some (-2:Int),some (0:Int)]⟩,
  ⟨3,1,[none,none,none],[none,some (-1:Int),some (-2:Int)]⟩,
  ⟨3,2,[none],[some (-2:Int)]⟩,
  ⟨3,2,[none],[some (-1:Int)]⟩,
  ⟨3,2,[none,none],[some (-2:Int),none]⟩,
  ⟨3,2,[none,none],[some (-1:Int),none]⟩,
  ⟨3,2,[none,none],[none,some (-2:Int)]⟩,
  ⟨3,2,[none,none],[none,some (-1:Int)]⟩,
  ⟨3,2,[none,none,none],[some (-2:Int),none,none]⟩,
  ⟨3,2,[none,none,none],[some (-1:Int),none,none]⟩,
  ⟨3,2,[none,none,none],[none,some (-2:Int),none]⟩,
  ⟨3,2,[none,none,none],[none,some (-1:Int),none]⟩,
  ⟨3,2,[none,none,none],[none,none,some (-2:Int)]⟩,
  ⟨3,2,[none,none,none],[none,none,some (-1:Int)]⟩,
  ⟨3,3,[],[]⟩,
  ⟨3,3,[some (-2:Int)],[some (-2:Int)]⟩,
  ⟨3,3,[some (-2:Int),none],[some (-2:Int),none]⟩,
  ⟨3,3,[some (-2:Int),none],[none,some (-2:Int)]⟩,
  ⟨3,3,[some (-2:Int),none,none],[some (-2:Int),none,none]⟩,
  ⟨3,3,[some (-2:Int),none,none],[none,some (-2:Int),none]⟩,
  ⟨3,3,[some (-2:Int),none,none],[none,none,some (-2:Int)]⟩,
  ⟨3,3,[some (-2:Int),none,none,none],[some (-2:Int),none,none,none]⟩,
  ⟨3,3,[some (-2:Int),none,none,none],[none,some (-2:Int),none,none]⟩,
  ⟨3,3,[some (-2:Int),none,none,none],[none,none,some (-2:Int),none]⟩,
  ⟨3,3,[some (-2:Int),none,none,none],[none,none,none,some (-2:Int)]⟩,
  ⟨3,3,[none],[none]⟩,
  ⟨3,3,[none,some (-2:Int)],[some (-2:Int),none]⟩,
  ⟨3,3,[none,some (-2:Int)],[none,some (-2:Int)]⟩,
  ⟨3,3,[none,some (-2:Int),none],[some (-2:Int),none,none]⟩,
  ⟨3,3,[none,some (-2:Int),none],[none,some (-2:Int),none]⟩,
  ⟨3,3,[none,some (-2:Int),none],[none,none,some (-2:Int)]⟩,
  ⟨3,3,[none,some (-2:Int),none,none],[some (-2:Int),none,none,none]⟩,
  ⟨3,3,[none,some (-2:Int),none,none],[none,some (-2:Int),none,none]⟩,
  ⟨3,3,[none,some (-2:Int),none,none],[none,none,some (-2:Int),none]⟩,
  ⟨3,3,[none,some (-2:Int),none,none],[none,none,none,some (-2:Int)]⟩,
  ⟨3,3,[none,none],[none,none]⟩,
  ⟨3,3,[none,none,some (-2:Int)],[some (-2:Int),none,none]⟩,
  ⟨3,3,[none,none,some (-2:Int)],[none,some (-2:Int),none]⟩,
  ⟨3,3,[none,none,some (-2:Int)],[none,none,some (-2:Int)]⟩,
  ⟨3,3,[none,none,some (-2:Int),none],[some (-2:Int),none,none,none]⟩,
  ⟨3,3,[none,none,some (-2:Int),none],[none,some (-2:Int),none,none]⟩,
  ⟨3,3,[none,none,some (-2:Int),none],[none,none,some (-2:Int),none]⟩,
  ⟨3,3,[none,none,some (-2:Int),none],[none,none,none,some (-2:Int)]⟩,
  ⟨3,3,[none,none,none],[none,none,none]⟩,
  ⟨3,3,[none,none,none,some (-2:Int)],[some (-2:Int),none,none,none]⟩,
  ⟨3,3,[none,none,none,some (-2:Int)],[none,some (-2:Int),none,none]⟩,
  ⟨3,3,[none,none,none,some (-2:Int)],[none,none,some (-2:Int),none]⟩,
  ⟨3,3,[none,none,none,some (-2:Int)],[none,none,none,some (-2:Int)]⟩
]

def markOddBits : Nat := 0xf7f7fdff9555354c71040d523d9b965

def colorRows : Array Nat := #[
  0x1e282021600000,
  0x1002400000000000000000000000000001801a000001800000,
  0x2c000003c004000000000000000000000240000026002802400000,
  0x28300002a383002800003,
  0x5000000500000054006000000000000003000000300000032003803000000,
  0x480000048000004c00500000000000000000000000000000000000000000000000003600000360000038004003600000,
  0x6c000006c000006c0000070008000000000000000000000000000000000000000000,
  0x6000000600000060000006400700000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x5804400000000000000000000000000000078a48800004400000,
  0x460060000000000000000000000000000004a848004600009,
  0x5e8ca0c5000000,
  0xb0088000000000000000000000000000090054000005200000,
  0x520000000009005400000000000000000000088000000000f0090000000000000000005400000000098058000005400000,
  0x9005200000560000000000000000000000000f0088000009800000000000000000000098054000005a000005600000,
  0x50000005e00a000000000000000000000005e8c0006a9cb915e00000,
  0x88000000000f0090000000000000000005200000000090054000000000000000000060000000000b0064000006000000,
  0xf0088000009800000000000000000000090052000005600000000000000000000000b00600000066000006200000,
  0xa000000bc01400000000000000000000072000007400c007200000,
  0x720000072000007400c000000000000000000bc00000bc00000d401700000000000000740000074000007600d007400000,
  0x78a40007aacd807800012,
  0x780000078000007a00d8000000000000000000000000000000000000000000000000007aac0007aac0007cb8e807a00013,
  0xbc00000bc00000d401700000000000000720000072000007400c00000000000000007e000007e000008000f007e00000,
  0x780000078000007a00d800000000000000082c400082c400084d0f808200016,
  0xf000000f000000f401b000000000000000000000000000000000000000000,
  0xf400000f400000f400000f801d000000000000000000000000000000000000000000,
  0x10400001040000104000010801f000000000000000000000000000000000000000000,
  0xe400000e400000e801800000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xe800000e800000e800000ec01a00000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xe800000e800000e800000ec01a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10400001040000104000010801f00000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xfc00000fc00000fc000010001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x11808e0000000000000000000000000000011808e0000000000000000000000000000012a193140008e00000,
  0x11000000000900000000000000000000000110000000009000000000000000000000001220000000097180009000000,
  0x14009e0000000000000000000000000000017a3a31c0009e00000,
  0xa0014800000000000000000000000000000a521800a000022,
  0x9e000000001780a200000000000000000009e000000001780a20000000000000000000a31c0000001aa7ab28000a200000,
  0xa0000000000000a40180000000000000000a0000000000000a40180000000000000000a5200000000000ad31b00a400024,
  0x17809e00000a6000000000000000000000017809e00000a600000000000000000000001aa7a31c000af34000a600000,
  0xa000000a801880000000000000000000000a000000a801880000000000000000000000a520000b139b80a800026,
  0xcd41e29b600000,
  0x28013c0000000000000000000000000001c80ba00000b800000,
  0xb8000000001c80ba0000000000000000000013c000000002f014400000000000000000ba000000001d00be00000ba00000,
  0x1c80b800000bc0000000000000000000000002f013c000014c000000000000000000001d00ba00000c000000bc00000,
  0xba00000ba000000001d00be000000000000ba00000ba000000001d00be00000000000001440000144000000003501540000000000be00000be000000001d80c400000be00000,
  0xbc000000001d00ba00000c0000000000000bc000000001d00ba00000c0000000000000014c00000000350144000015c0000000000c0000000001d80be00000c600000c000000,
  0x1d00bc00000bc00000c20000000000000001d00bc00000bc00000c20000000000000000035014c000014c000016400000000000001d80c000000c000000c800000c200000,
  0xb600000cc01e00000000000000000000000cd40000e1520b1cc00000,
  0x13c000000002f014400000000000000000b8000000001c80ba0000000000000000000ce000000001f80d200000ce00000,
  0x2f013c000014c000000000000000000001c80b800000bc00000000000000000000001f80ce00000d400000d000000,
  0xce00000ce000000001f80d200000000000001440000144000000003501540000000000ba00000ba000000001d00be000000000000d200000d2000000002000d800000d200000,
  0xd0000000001f80ce00000d4000000000000014c00000000350144000015c0000000000bc000000001d00ba00000c0000000000000d4000000002000d200000da00000d400000,
  0x1f80d000000d000000d60000000000000000035014c000014c000016400000000000001d00bc00000bc00000c20000000000000002000d400000d400000dc00000d600000,
  0xcc00000cc00000e00208000000000000000cc00000cc00000e00208000000000000000e150000e150000f16a238e000000,
  0x1440000144000000003501540000000000ce00000ce000000001f80d2000000000000ce00000ce000000001f80d2000000000000e200000e2000000002180e800000e200000,
  0x14c00000000350144000015c0000000000d0000000001f80ce00000d4000000000000d0000000001f80ce00000d4000000000000e4000000002180e200000ea00000e400000,
  0x35014c000014c000016400000000000001f80d000000d000000d60000000000000001f80d000000d000000d60000000000000002180e400000e400000ec00000e600000,
  0x16c000019803c000000000000000000000000000000000000000000,
  0x198000019800001c0041000000000000000000000000000000000000000000,
  0x1c000001c000001c000001e0044000000000000000000000000000000000000000000,
  0x17000001780000000039,
  0x17800001780000184000000003a,
  0x184000018400001840000194000000003b,
  0x198000019800001c004100000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1c000001c000001c000001e004400000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1a000001a000001ac000000003f,
  0x1ac00001ac00001ac00001bc0000000040,
  0x1c000001c000001c000001e00440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1cc00001cc00001cc00001dc0000000043,
  0x24000000000000000000000000000000000240000000000000000000000000000000002400000000000000000000000000000000025c600000000000000,
  0x23800000000000000000000000000000000238000000000000000000000000000000002380000000000000000000000000000000024c5000000000000000000000,
  0x2800000000000000000000000000000000028000000000000000000000000000000000294800000000000000,
  0x278000000000000000000000000000000002780000000000000000000000000000000028c7000000000000000000000,
  0x2900000000000000000000000000000000029000000000000000000000000000000000290000000000000000000000000000000002b4c00000000000000,
  0x2a0000000000000000000000000000000002a0000000000000000000000000000000002a0000000000000000000000000000000002c4e00000000000000,
  0x2880000000000000000000000000000000028800000000000000000000000000000000288000000000000000000000000000000002aca000000000000000000000,
  0x2880000000000000000000000000000000028800000000000000000000000000000000288000000000000000000000000000000002aca0000000000000000000000000000,
  0x2a0000000000000000000000000000000002a0000000000000000000000000000000002a0000000000000000000000000000000002c4e000000000000000000000,
  0x2980000000000000000000000000000000029800000000000000000000000000000000298000000000000000000000000000000002bcd0000000000000000000000000000,
  0x2d800000000000000000000000000000000335000000000000000,
  0x2e0000000000000000000000000000000003380000004f,
  0x3300000000000000000000000000000000033000000000000000000000000000000000385400000000000000,
  0x338000000000000000000000000000000003380000000000000000000000000000000038800000051,
  0x33000000000000000000000000000000000330000000000000000000000000000000003854000000000000000000000,
  0x340000000000000000000000000000000003400000000000000000000000000000000039000000053,
  0x3800000000000000000000000000000000038000000000000000000000000000000000380000000000000000000000000000000003c5a00000000000000,
  0x3880000000000000000000000000000000038800000000000000000000000000000000388000000000000000000000000000000003c800000055,
  0x3800000000000000000000000000000000038000000000000000000000000000000000380000000000000000000000000000000003c5a000000000000000000000,
  0x3900000000000000000000000000000000039000000000000000000000000000000000390000000000000000000000000000000003d000000057,
  0x3800000000000000000000000000000000038000000000000000000000000000000000380000000000000000000000000000000003c5a0000000000000000000000000000,
  0x3980000000000000000000000000000000039800000000000000000000000000000000398000000000000000000000000000000003d800000059,
  0x5c0000000,
  0x5b0000000000000000000000000000000000000000000000000,
  0x660000000000000000000000000000000000000000000000000,
  0x6600000000000000000000000000000000000000000000000000000000,
  0x700000000000000000000000000000000000000000000000000,
  0x7000000000000000000000000000000000000000000000000000000000,
  0x70000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000,
  0x7800000000000000000000000000000000000000000000000000000000,
  0x78000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000000000000000000000000,
  0x680000000,
  0x66000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x78000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x730000000,
  0x7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7c0000000,
  0x780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

def subsets : Array (List Nat) := #[
  [0],
  [10],
  [1,3,9,14],
  [39],
  [11,19,34,46],
  [2,8,11,19,34,46],
  [5,12,13,15,16,20,22,32,36,38,52],
  [2,11,19,34,46],
  [8,11,19,34,46],
  [0,39],
  [90],
  [40,59,79,101],
  [17,33,40,59,79,101],
  [26,41,42,47,48,60,64,71,81,83,111],
  [17,40,59,79,101],
  [33,40,59,79,101],
  [10,90],
  [4,18,26,31,35,41,42,47,48,60,64,71,81,83,111],
  [9,14,17,40,59,79,101],
  [3,14,33,40,59,79,101],
  [18,21,26,35,37,41,42,47,48,60,64,71,81,83,111],
  [7,27,28,30,43,44,45,49,50,51,53,54,55,61,65,67,69,74,75,77,85,87,89,119],
  [18,21,26,41,42,47,48,60,64,71,81,83,111],
  [18,21,26,31,35,41,42,47,48,60,64,71,81,83,111],
  [26,35,37,41,42,47,48,60,64,71,81,83,111],
  [14,17,33,40,59,79,101],
  [4,18,26,35,37,41,42,47,48,60,64,71,81,83,111],
  [4,18,26,41,42,47,48,60,64,71,81,83,111],
  [26,31,35,41,42,47,48,60,64,71,81,83,111],
  [1,3,9,14,40,59,79,101],
  [91],
  [56,78,91],
  [92,93,102,103],
  [56,91],
  [78,91],
  [23,57,70,80,92,93,102,103],
  [34,46,56,91],
  [19,46,78,91],
  [57,62,80,82,92,93,102,103],
  [94,95,96,104,105,106,112,113,114],
  [57,62,92,93,102,103],
  [57,62,70,80,92,93,102,103],
  [80,82,92,93,102,103],
  [46,56,78,91],
  [23,57,80,82,92,93,102,103],
  [23,57,92,93,102,103],
  [70,80,92,93,102,103],
  [11,19,34,46,91],
  [23,57,62,70,80,82,92,93,102,103],
  [6,24,25,58,68,72,73,84,94,95,96,104,105,106,112,113,114],
  [23,32,36,38,52,57,62,92,93,102,103],
  [23,57,62,70,80,92,93,102,103],
  [5,20,22,52,70,80,82,92,93,102,103],
  [19,34,46,56,78,91],
  [19,46,56,78,91],
  [23,57,70,80,82,92,93,102,103],
  [34,46,56,78,91],
  [8,34,46,56,78,91],
  [15,16,22,23,32,36,38,52,57,92,93,102,103],
  [11,19,34,46,78,91],
  [2,19,46,56,78,91],
  [5,13,16,20,22,38,52,70,80,92,93,102,103],
  [11,19,34,46,56,91],
  [25,29,58,63,73,76,84,86,94,95,96,104,105,106,112,113,114],
  [38,52,57,62,70,80,92,93,102,103],
  [22,23,52,57,80,82,92,93,102,103],
  [58,63,66,84,86,88,94,95,96,104,105,106,112,113,114],
  [97,98,99,100,107,108,109,110,115,116,117,118,120,121,122,123],
  [58,63,66,94,95,96,104,105,106,112,113,114],
  [58,63,66,68,72,73,84,94,95,96,104,105,106,112,113,114],
  [58,63,66,73,76,84,86,94,95,96,104,105,106,112,113,114],
  [84,86,88,94,95,96,104,105,106,112,113,114],
  [52,57,62,80,82,92,93,102,103],
  [52,57,62,70,80,82,92,93,102,103],
  [6,24,25,58,84,86,88,94,95,96,104,105,106,112,113,114],
  [23,52,57,62,80,82,92,93,102,103],
  [23,52,57,62,70,80,82,92,93,102,103],
  [25,29,58,63,84,86,88,94,95,96,104,105,106,112,113,114],
  [25,29,58,63,94,95,96,104,105,106,112,113,114],
  [57,62,70,80,82,92,93,102,103],
  [25,29,58,63,68,72,73,84,94,95,96,104,105,106,112,113,114],
  [32,36,38,52,57,62,92,93,102,103],
  [22,23,52,57,70,80,82,92,93,102,103],
  [73,76,84,86,94,95,96,104,105,106,112,113,114],
  [16,22,23,38,52,57,70,80,92,93,102,103],
  [23,57,62,80,82,92,93,102,103],
  [6,24,25,58,73,76,84,86,94,95,96,104,105,106,112,113,114],
  [23,38,52,57,62,70,80,92,93,102,103],
  [5,20,22,52,80,82,92,93,102,103],
  [6,24,25,58,94,95,96,104,105,106,112,113,114],
  [23,57,62,92,93,102,103],
  [68,72,73,84,94,95,96,104,105,106,112,113,114],
  [70,80,82,92,93,102,103],
  [2,8,11,19,34,46,56,78,91],
  [5,12,13,15,16,20,22,32,36,38,52,92,93,102,103],
  [2,11,19,34,46,56,91],
  [8,11,19,34,46,78,91],
  [79,101],
  [59,101],
  [101],
  [71,81,83,111],
  [26,60,64,111],
  [59,79,101],
  [33,79,101],
  [47,48,64,71,81,83,111],
  [17,59,101],
  [26,42,48,60,64,83,111],
  [83,111],
  [64,111],
  [111],
  [48,64,83,111],
  [69,74,75,77,85,87,89,119],
  [7,27,28,30,61,65,67,119],
  [26,60,64,71,81,83,111],
  [35,37,71,81,83,111],
  [53,54,55,67,69,74,75,77,85,87,89,119],
  [31,35,71,81,83,111],
  [26,47,48,60,64,71,81,83,111],
  [33,59,79,101],
  [18,21,26,60,64,111],
  [7,27,28,30,45,51,55,61,65,67,89,119],
  [26,42,48,60,64,71,81,83,111],
  [4,18,26,60,64,111],
  [17,59,79,101],
  [17,33,59,79,101],
  [26,42,47,48,60,64,71,81,83,111],
  [31,35,47,48,64,71,81,83,111],
  [9,14,79,101],
  [21,35,37,47,48,64,71,81,83,111],
  [30,49,50,51,53,54,55,65,67,69,74,75,77,85,87,89,119],
  [21,47,48,64,71,81,83,111],
  [21,31,35,47,48,64,71,81,83,111],
  [35,37,47,48,64,71,81,83,111],
  [14,33,79,101],
  [4,18,26,42,48,60,64,83,111],
  [3,14,59,101],
  [18,21,26,37,42,48,60,64,83,111],
  [7,27,28,30,44,45,50,51,54,55,61,65,67,77,87,89,119],
  [18,21,26,42,48,60,64,83,111],
  [26,37,42,48,60,64,83,111],
  [14,17,59,101],
  [4,18,26,37,42,48,60,64,83,111],
  [77,87,89,119],
  [30,65,67,119],
  [64,83,111],
  [37,83,111],
  [54,55,67,77,87,89,119],
  [21,64,111],
  [30,51,55,65,67,89,119],
  [89,119],
  [67,119],
  [119],
  [55,67,89,119],
  [64,71,81,83,111],
  [48,64,71,81,83,111],
  [21,37,48,64,83,111],
  [30,50,51,54,55,65,67,77,87,89,119],
  [21,48,64,83,111],
  [37,48,64,83,111],
  [14,101],
  [26,60,64,83,111],
  [26,48,60,64,83,111],
  [78],
  [102,103],
  [56],
  [93,103],
  [103],
  [80,82],
  [112,113,114],
  [70,80],
  [57,62],
  [96,106,114],
  [23,57],
  [56,78],
  [93,102,103],
  [70,80,102,103],
  [34,46],
  [62,80,82,102,103],
  [104,105,106,112,113,114],
  [62,102,103],
  [62,70,80,102,103],
  [80,82,102,103],
  [46,78],
  [23,57,93,103],
  [19,46],
  [57,62,82,93,103],
  [95,96,105,106,113,114],
  [57,62,93,103],
  [82,93,103],
  [46,56],
  [23,57,82,93,103],
  [82],
  [113,114],
  [62],
  [106,114],
  [114],
  [62,82,103],
  [105,106,113,114],
  [62,103],
  [82,103],
  [46],
  [84,86,88],
  [120,121,122,123],
  [68,72,73,84],
  [73,76,84,86],
  [58,63,66],
  [100,110,118,123],
  [6,24,25,58],
  [25,29,58,63],
  [57,62,80,82],
  [96,106,112,113,114],
  [70,80,93,103],
  [23,57,102,103],
  [73,76,84,86,112,113,114],
  [38,52,70,80],
  [66,84,86,88,112,113,114],
  [115,116,117,118,120,121,122,123],
  [66,112,113,114],
  [66,68,72,73,84,112,113,114],
  [66,73,76,84,86,112,113,114],
  [84,86,88,112,113,114],
  [52,80,82],
  [52,70,80,82],
  [70,80,82],
  [68,72,73,84,112,113,114],
  [32,36,38,52],
  [57,62,80,82,102,103],
  [96,104,105,106,112,113,114],
  [62,93,102,103],
  [62,70,80,93,102,103],
  [23,57,80,82,102,103],
  [46,56,78],
  [70,80,93,102,103],
  [34,46,91],
  [25,29,58,63,96,106,114],
  [22,23,52,57],
  [58,63,66,88,96,106,114],
  [99,100,109,110,117,118,122,123],
  [58,63,66,96,106,114],
  [88,96,106,114],
  [52,57,62],
  [6,24,25,58,88,96,106,114],
  [23,52,57,62],
  [25,29,58,63,88,96,106,114],
  [57,62,80,82,93,103],
  [95,96,105,106,112,113,114],
  [57,62,70,80,93,103],
  [82,93,102,103],
  [23,57,82,93,102,103],
  [23,57,62],
  [6,24,25,58,96,106,114],
  [5,20,22,52],
  [23,57,93,102,103],
  [19,46,91],
  [23,57,70,80,93,102,103],
  [57,62,80,82,93,102,103],
  [95,96,104,105,106,112,113,114],
  [62,92,93,102,103],
  [57,62,70,80,93,102,103],
  [82,92,93,102,103],
  [23,57,80,82,93,102,103],
  [62,70,80,82,102,103],
  [68,72,73,84,104,105,106,112,113,114],
  [32,36,38,52,62,102,103],
  [70,80,82,102,103],
  [34,46,78],
  [8,34,46,78],
  [15,16,22,32,36,38,52,102,103],
  [29,63,73,76,84,86,104,105,106,112,113,114],
  [38,52,62,70,80,102,103],
  [22,52,80,82,102,103],
  [63,66,84,86,88,104,105,106,112,113,114],
  [107,108,109,110,115,116,117,118,120,121,122,123],
  [63,66,104,105,106,112,113,114],
  [63,66,68,72,73,84,104,105,106,112,113,114],
  [63,66,73,76,84,86,104,105,106,112,113,114],
  [84,86,88,104,105,106,112,113,114],
  [52,62,80,82,102,103],
  [52,62,70,80,82,102,103],
  [29,63,84,86,88,104,105,106,112,113,114],
  [29,63,104,105,106,112,113,114],
  [29,63,68,72,73,84,104,105,106,112,113,114],
  [22,52,70,80,82,102,103],
  [73,76,84,86,104,105,106,112,113,114],
  [16,22,38,52,70,80,102,103],
  [23,57,62,82,93,103],
  [6,24,25,58,95,96,105,106,113,114],
  [23,57,62,93,103],
  [5,20,22,52,82,93,103],
  [19,46,56],
  [2,19,46,56],
  [5,13,16,20,22,38,52,93,103],
  [25,29,58,63,76,86,95,96,105,106,113,114],
  [38,52,57,62,93,103],
  [22,23,52,57,82,93,103],
  [58,63,66,86,88,95,96,105,106,113,114],
  [98,99,100,108,109,110,116,117,118,121,122,123],
  [58,63,66,95,96,105,106,113,114],
  [58,63,66,76,86,95,96,105,106,113,114],
  [86,88,95,96,105,106,113,114],
  [52,57,62,82,93,103],
  [6,24,25,58,86,88,95,96,105,106,113,114],
  [23,52,57,62,82,93,103],
  [25,29,58,63,86,88,95,96,105,106,113,114],
  [25,29,58,63,95,96,105,106,113,114],
  [76,86,95,96,105,106,113,114],
  [16,22,23,38,52,57,93,103],
  [6,24,25,58,76,86,95,96,105,106,113,114],
  [23,38,52,57,62,93,103],
  [86,88],
  [121,122,123],
  [76,86],
  [63,66],
  [110,118,123],
  [29,63],
  [62,82],
  [106,113,114],
  [76,86,113,114],
  [38,52],
  [66,86,88,113,114],
  [116,117,118,121,122,123],
  [66,113,114],
  [66,76,86,113,114],
  [86,88,113,114],
  [52,82],
  [29,63,106,114],
  [22,52],
  [63,66,88,106,114],
  [109,110,117,118,122,123],
  [63,66,106,114],
  [88,106,114],
  [52,62],
  [29,63,88,106,114],
  [88],
  [122,123],
  [66],
  [118,123],
  [123],
  [66,88,114],
  [117,118,122,123],
  [66,114],
  [88,114],
  [52],
  [62,80,82],
  [106,112,113,114],
  [70,80,103],
  [62,80,82,103],
  [105,106,112,113,114],
  [62,70,80,103],
  [82,102,103],
  [29,63,76,86,105,106,113,114],
  [38,52,62,103],
  [22,52,82,103],
  [63,66,86,88,105,106,113,114],
  [108,109,110,116,117,118,121,122,123],
  [63,66,105,106,113,114],
  [63,66,76,86,105,106,113,114],
  [86,88,105,106,113,114],
  [52,62,82,103],
  [29,63,86,88,105,106,113,114],
  [29,63,105,106,113,114],
  [76,86,105,106,113,114],
  [16,22,38,52,103],
  [57,62,82],
  [96,106,113,114],
  [23,57,103],
  [57,62,82,103],
  [96,105,106,113,114],
  [62,93,103],
  [23,57,82,103]
]

def nextOddBits : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000001ffffffffffffffffc00003f9

def dfaRows : Array Nat := #[
  0x602,
  0xa04,
  0x50240000000200e06,
  0x180b,
  0x884000000003c1c0d,
  0x885000000004c240d,
  0x341a0d800001a0d06400000c05c2c15,
  0x885000000003c380d,
  0x884000000004c3a0d,
  0x3c11,
  0x3e00,
  0x208c0000000884220,
  0x20980000000944820,
  0x582c16800002c160ac0000150a45027,
  0x20980000000885c20,
  0x208c0000000945e20,
  0x6004,
  0x58391c00000371b0d400001a0cc6431,
  0x20f0000000094763a,
  0x20980000000fc7c3d,
  0x582c21000002c161080000209048027,
  0x24928924e001309a4c25800924a249200047231148843,
  0x582c21000002c161080000150a49e27,
  0x583929800002c1c94c000015148a250,
  0x582c16800002c160ac000020904a827,
  0x2098000000094aa2c,
  0x582c1680000371b96400002c160ae56,
  0x582c1680000371b96400001a16cb456,
  0x58391c000002c1c974000015148b850,
  0x5184000000180be5e,
  0x58000000000000000,
  0x598c0000001880000,
  0xc864000000064320000000000000000,
  0x598c0000000000000,
  0x58000000001880000,
  0xc862000000063339980000001940000,
  0x5830000000188d268,
  0x598c000000030d66a,
  0xc864368000064321b40000361b00000,
  0x371b8dc00001b8dc6e00000dc6e370000000000000000,
  0xc864368000064321b40000000000000,
  0xc862368000064311b40000001940000,
  0xc864000000064320000000361b00000,
  0x598c000000188de64,
  0xc864000000063319980000361b00000,
  0xc864000000063319980000000000000,
  0xc862000000064310000000001940000,
  0x884000000003c1c0d,
  0xc862368000063339980000361940000,
  0x371b8ca00001b8dc6500000cc66391c40000001c00000,
  0xd062348000077339d800003a994e873,
  0xc862368000063339980000001940000,
  0xd47c3d8000063339980000359e8f278,
  0x5830000000030fc7d,
  0x598c000000030d66a,
  0xc862000000063339980000361940000,
  0x5830000000188d268,
  0x8840000000200fe68,
  0x10c8642800000d0783800004220d0481,
  0x884000000003c1c0d,
  0x8a2000000003d0e6a,
  0x11a0d47000008d082300000458391489,
  0x884000000003c1c0d,
  0x371b0d800001b5229148000da9148a40000047a3c0000,
  0xc862378000064311bc0000361952692,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc6e3725c00964b2580000,
  0x130984c26000984c26130004c26130980026130984c0000000000000000,
  0x371b8dc97001b8dc6e4b800dc6e3725c0000000000000,
  0x371b8ca97001b8dc654b800dc6e32a5c0000001c00000,
  0x371b0d897001b8d86c4b800dc6c3625c000047a3c0000,
  0x371b8dc00001b8dc6e00000dc6e3700000964b2580000,
  0xc864368000064321b40000361b1326e,
  0xc862368000064311b4000036195326e,
  0x371b8dc00001b8dc6e00000cc66331c400964b2580000,
  0xc864368000063319980000361b1326e,
  0xc86236800006333998000036195326e,
  0x371b8dc00001b4da6d48000da6d36a4000964b2580000,
  0x371b8dc00001b4da6d48000da6d36a400000000000000,
  0xc862368000064311b40000361940000,
  0x371b8ca00001b4da9a48000da6d4d2400000001c00000,
  0xd062348000068311a400003a994e873,
  0xc86236800006333998000037a6d2a94,
  0x371b0d800001b8d86c00000dc6c36000000047a3c0000,
  0x140684f800006a061ac00004f1a53a9c,
  0xc864368000063319980000361b00000,
  0x371b0d800001b8d86c00000cca1509c4000047a3c0000,
  0xc86237800006333a880000361952692,
  0xd46a3d8000063319980000359acf278,
  0x371b8dc00001b8dc6e00000cc66331c40000000000000,
  0xc864368000063319980000000000000,
  0x371b8ca00001b8dc6500000dc6e328000000001c00000,
  0xc862000000064310000000361940000,
  0x885000000004c240d,
  0x341a0d800001a0d06400000c05c2c15,
  0x885000000003c380d,
  0x884000000004c3a0d,
  0x7c00000000148a3,
  0x7d4ca5,
  0x14e00,
  0x146005200000a30029000005500152a8,
  0x14aa55680000000000000005329958ab,
  0x7c00000007d5eae,
  0x208c0000002c560a3,
  0x16eb75b00000201108400005aad166b2,
  0x22e400000008970a5,
  0x17c205f80000be11af400005e08576ba,
  0x5380000000029c00000000182c0,
  0x53a9d86c2,
  0x18800,
  0x192a36400000a50fa98000063a918cc5,
  0x542a800a9002a154005480150aa002a400cd6600196ca,
  0x55aad56d1002b55aad6800000000000000ac562b19ece,
  0x15ca56a80000a30029000006a299a6d2,
  0x16eb75b00000b75bad800006bb5daca8,
  0x6f37dbcdd002c96ab45980164b55a2cc00dc6db69b2d8,
  0x146b15800000a358ac0000055389c2e0,
  0x1d0e873800002011084000073395c8e3,
  0x208c0000003a9d2ae,
  0x17cbe7600000be5f3b000005e2f1d6ab,
  0x78ae974f4003cd7ebf79001e2bd5ebc000ef5daeddced,
  0x1d0207c80000e811be000007b885ecf5,
  0x14aa55680000b95cbf000005c2e1f6fa,
  0x23f8000000089faae,
  0x2098000000095feae,
  0x1d02c82800002c10410000081c0a0300,
  0x16f0a848000020128bc00005ac220f06,
  0x20c00000002c6190b,
  0x16eb787800002c160b400008743a1ab2,
  0x8b45e2d180045a2f168a8004e2a148a0011489c4a2310,
  0x16eb7878000020110b800005aad232b2,
  0x16f0a8d80000201289000005ac223506,
  0x16eb75b000002c160ac00008743a38b2,
  0x20980000002c63ab7,
  0x17c205f8000122134840000900ba3f1e,
  0x22e40000000c24923,
  0x17c2c9380000be1649c0000930aa4aba,
  0x96cb44f30004be5e2d970025b2d15cb0012b950a25328,
  0x17c2c9380000be1649c00005e0a662ba,
  0x17c205f80000be11af40000930be64ba,
  0x22e400000009666be,
  0x17c205f80001221348400009a892691e,
  0x6000000c1003000000608018000003040138000026f36,
  0x61309853b0000000000000000000000000c361b0e7539,
  0x5380000000029c000053a9e7b3c,
  0x192a36400000c951b2000009faaa7cc0,
  0xa2d155144003158ea4630018ac7523180143a12a68340,
  0x192c9a380000a552ab4000063b1e8cc2,
  0xa63158b4d0053190c8a580156a6532b0014a6331a9348,
  0xc4000000000620000000003100000000029f4e,
  0xc462312a350,
  0x2a400,
  0xabb018156003094ea76180184a753b0c015560b06a953,
  0x146005200000a3002900000ad29eb358,
  0x16ea3af00000ae0fabc0000aea92b95b,
  0x192b7b080000be102fc0000b02d6bec5,
  0xb3d9d65680059eceb6b300174bc10aec0165b22cec762,
  0x192b7b080000a5112e0000063ad2d2c5,
  0x192a36400000be11af40000b02c2d4c5,
  0x22e40000002c6d6c9,
  0x14aa5b700000000029c00005329adb6c,
  0x17caeb900000a50fa980000b8abee16f,
  0x58000000001880000,
  0xc864000000000000000000000000000,
  0x598c0000000000000,
  0xc800000000064000000000000000000,
  0xc800000000000000000000000000000,
  0xc864000000064320000000361b00000,
  0x371b8dc00000000000000000000000000000000000000,
  0x62000000000310000000001940000,
  0xc864368000064321b40000000000000,
  0x370000000001b8000000000dc00000000000000000000,
  0x63319980000000000000,
  0x598c0000001880000,
  0xc864000000064000000000000000000,
  0xc862000000000310000000001940000,
  0x5830000000188d268,
  0xc864368000064320000000361b00000,
  0x371b8dc00001b8dc6e000000000000000000000000000,
  0xc864368000000000000000000000000,
  0xc862368000000310000000001940000,
  0xc864000000064320000000361b00000,
  0x598c000000188de64,
  0xc800000000063319980000000000000,
  0x598c000000030d66a,
  0xc864368000064321b40000360000000,
  0x371b80000001b8dc0000000dc6e000000000000000000,
  0xc864368000064321b40000000000000,
  0xc800000000064000000000360000000,
  0x598c000000188de64,
  0xc800000000063319980000360000000,
  0xc800000000064000000000360000000,
  0x371b80000000000000000000000000000000000000000,
  0xc864368000000000000000000000000,
  0x370000000001b80000000000000000000000000000000,
  0x370000000000000000000000000000000000000000000,
  0xc864368000064000000000360000000,
  0x371b80000001b8dc00000000000000000000000000000,
  0xc864368000000000000000000000000,
  0xc800000000064000000000360000000,
  0x598c000000188de64,
  0x371b8dc00001b8dc6e00000dc6e3700000964b2580000,
  0x130984c2600000000000000000000000000000000000000000000000000,
  0xca00000000065000000000328000000001c00000,
  0x1b0d80000000d86c00000006c36000000047a3c0000,
  0x371b8dc97001b8dc6e4b800dc6e3725c0000000000000,
  0x130000000000980000000004c0000000002600000000000000000000000,
  0xcc66331c40000000000000,
  0x1b4da6d48000da6d36a400000000000000,
  0xc864368000064321b40000361b00000,
  0x371b8dc00001b8000000000dc00000000000000000000,
  0xc862000000064310000000001940000,
  0xc864000000063319980000000000000,
  0x371b0d80000000d86c00000006c36000000047a3c0000,
  0xc862378000064311bc0000361952692,
  0x371b8dc97001b8dc6e00000dc6e3700000964b2580000,
  0x130984c26000984c2613000000000000000000000000000000000000000,
  0x371b8dc97000000000000000000000000000000000000,
  0x371b8ca97000000065000000000328000000001c00000,
  0x371b0d89700000d86c00000006c36000000047a3c0000,
  0x371b8dc00001b8dc6e00000dc6e3700000964b2580000,
  0xc864368000064321b40000361b1326e,
  0xc862368000064311b4000036195326e,
  0xc862000000064310000000361940000,
  0x371b8ca00000000065000000000328000000001c00000,
  0xd062348000068311a400003a994e873,
  0xc864368000064321b40000361b00000,
  0x371b8dc00001b8dc6e00000dc00000000000000000000,
  0xc864368000064000000000000000000,
  0xc862368000064310000000001940000,
  0xc864000000063319980000361b00000,
  0x598c000000188de64,
  0xc862000000064310000000001940000,
  0x5830000000188d268,
  0x370000000001b4da6d48000da6d36a400000000000000,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc6e3725c0096000000000,
  0x130980000000984c00000004c2600000002613000000000000000000000,
  0x371b8dc97001b8dc6e4b800dc6e3725c0000000000000,
  0x370000000001b8000000000dc00000000096000000000,
  0xc864368000064321b40000361b1326e,
  0x370000000001b8000000000cc66331c40096000000000,
  0xc864368000063319980000361b1326e,
  0x370000000001b4da6d48000da6d36a400096000000000,
  0xc864368000064321b40000361b00000,
  0x371b8dc00001b8dc0000000dc6e000000000000000000,
  0xc862368000064311b40000001940000,
  0xc864000000064000000000360000000,
  0xc864000000063319980000360000000,
  0xc864368000063319980000000000000,
  0x370000000001b8000000000cc66331c40000000000000,
  0xd46a3d8000063319980000359acf278,
  0xc864000000063319980000000000000,
  0x598c000000030d66a,
  0xc862000000063339980000001940000,
  0xc864368000064321b40000361b00000,
  0x371b8dc00001b8dc6e00000dc6e000000000000000000,
  0xc864368000064320000000000000000,
  0xc862368000064311b40000001940000,
  0xc864000000064320000000360000000,
  0xc864000000063319980000361b00000,
  0xc862368000064310000000361940000,
  0x371b8ca00001b8dc65000000000328000000001c00000,
  0xd062348000068311a400003a994e873,
  0xc862000000064310000000361940000,
  0x5830000000188d268,
  0x8840000000200fe68,
  0x10c8642800000d0783800004220d0481,
  0x371b0d800001b5229148000006c36000000047a3c0000,
  0xc862378000064311bc0000361952692,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc6e3700000964b2580000,
  0x130984c26000984c26130004c2613098000000000000000000000000000,
  0x371b8dc97001b8dc6e4b8000000000000000000000000,
  0x371b8ca97001b8dc654b8000000328000000001c00000,
  0x371b0d897001b8d86c4b800006c36000000047a3c0000,
  0x371b8dc00001b8dc6e00000dc6e3700000964b2580000,
  0xc864368000064321b40000361b1326e,
  0xc862368000064311b4000036195326e,
  0x371b8dc00001b4da6d48000dc6e3700000964b2580000,
  0x371b8dc00001b4da6d480000000000000000000000000,
  0x371b8ca00001b4da9a480000000328000000001c00000,
  0xc86236800006333998000037a6d2a94,
  0x371b0d800001b8d86c00000006c36000000047a3c0000,
  0x140684f800006a061ac00004f1a53a9c,
  0xc864368000063319980000360000000,
  0x371b80000001b8dc0000000cc66331c40000000000000,
  0xc864368000063319980000000000000,
  0xd46a3d8000063319980000359acf278,
  0x598c000000030d66a,
  0x8a2000000003d0e6a,
  0x11a0d47000008d082300000458391489,
  0x371b00000001b5226d48000da9136a400000478000000,
  0xc862378000064311bc0000361952692,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc6e3725c00964b0000000,
  0x130984c00000984c26000004c2613000002613098000000000000000000,
  0x371b8dc97001b8dc6e4b800dc6e3725c0000000000000,
  0x371b0dc97001b8d86e4b800dc6c3725c0000478000000,
  0x371b80000001b8dc0000000dc6e0000000964b0000000,
  0xc864368000064321b40000361b1326e,
  0x371b80000001b8dc0000000cc66331c400964b0000000,
  0xc864368000063319980000361b1326e,
  0x371b80000001b4da6d48000da6d36a4000964b0000000,
  0x371b80000001b4da6d48000da6d36a400000000000000,
  0x371b00000001b8d80000000dc6c000000000478000000,
  0x140684f800006a061ac00004f1a53a9c,
  0x371b00000001b8d80000000cca1331c40000478000000,
  0xc86237800006333a880000361952692,
  0x371b80000001b8dc0000000dc6e0000000964b0000000,
  0x130984c0000000000000000000000000000000000000000000000000000,
  0x1b0000000000d80000000006c000000000478000000,
  0x371b8dc97001b8dc6e4b8000000000000000000000000,
  0x130000000000980000000004c0000000000000000000000000000000000,
  0x1b4da6d480000000000000000000000000,
  0xc864368000064000000000360000000,
  0x371b80000001b80000000000000000000000000000000,
  0x371b0000000000d80000000006c000000000478000000,
  0xc862378000064311bc0000361952692,
  0x371b8dc97001b8dc0000000dc6e0000000964b0000000,
  0x130984c00000984c2600000000000000000000000000000000000000000,
  0x371b8dc97000000000000000000000000000000000000,
  0x371b0dc9700000d80000000006c000000000478000000,
  0x371b80000001b8dc0000000dc6e0000000964b0000000,
  0xc864368000064321b40000361b1326e,
  0x370000000001b4da6d480000000000000000000000000,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc00000000096000000000,
  0x130980000000984c00000004c2600000000000000000000000000000000,
  0x371b8dc97001b8dc6e4b8000000000000000000000000,
  0x370000000001b8000000000dc00000000096000000000,
  0xc864368000064321b40000361b1326e,
  0x370000000001b4da6d48000dc00000000096000000000,
  0x370000000001b8000000000dc00000000096000000000,
  0x13098000000000000000000000000000000000000000000000000000000,
  0x371b8dc97000000000000000000000000000000000000,
  0x13000000000098000000000000000000000000000000000000000000000,
  0x13000000000000000000000000000000000000000000000000000000000,
  0x371b8dc97001b8000000000dc00000000096000000000,
  0x130980000000984c0000000000000000000000000000000000000000000,
  0x371b8dc97000000000000000000000000000000000000,
  0x370000000001b8000000000dc00000000096000000000,
  0xc864368000064321b40000361b1326e,
  0xc864368000064320000000361b00000,
  0x371b8dc00001b80000000000000000000000000000000,
  0xc862000000000310000000001940000,
  0xc864368000064320000000361b00000,
  0x371b8dc00001b8dc00000000000000000000000000000,
  0xc862368000000310000000001940000,
  0xc864000000064000000000360000000,
  0x371b00000001b5226d48000006c000000000478000000,
  0xc862378000064311bc0000361952692,
  0xc864368000063319980000379bd2a94,
  0x371b8dc97001b8dc6e4b800dc6e0000000964b0000000,
  0x130984c00000984c26000004c2613000000000000000000000000000000,
  0x371b8dc97001b8dc6e4b8000000000000000000000000,
  0x371b0dc97001b8d86e4b800006c000000000478000000,
  0x371b80000001b8dc0000000dc6e0000000964b0000000,
  0xc864368000064321b40000361b1326e,
  0x371b80000001b4da6d48000dc6e0000000964b0000000,
  0x371b80000001b4da6d480000000000000000000000000,
  0x371b00000001b8d80000000006c000000000478000000,
  0x140684f800006a061ac00004f1a53a9c,
  0xc864368000064321b40000360000000,
  0x371b80000001b8000000000dc00000000000000000000,
  0xc800000000063319980000000000000,
  0xc864368000064321b40000360000000,
  0x371b80000001b8dc0000000dc00000000000000000000,
  0xc864368000064000000000000000000,
  0xc800000000063319980000360000000
]

end OeisA271648.Closure

/- Source module Closure. -/

namespace OeisA271648.Closure

open OeisA271648.Scanner
open OeisA271648.Transfer

abbrev Cid := Fin 124
abbrev State := Fin 370

def optionCode : Option (Fin 4) → Nat
  | none => 0
  | some k => k.val+1

def code : Letter → Nat
  | none => 0
  | some (r,c) => 1 + 5 * optionCode r + optionCode c

def color (k : Cid) : Mark := (markData[k.val]?).getD start
def markOdd (k : Cid) : Bool := markOddBits.testBit k.val
def nextOdd (i : State) : Bool := nextOddBits.testBit i.val

def colors (i : State) : Finset Cid :=
  (((subsets[i.val]?).getD []).map (fun k => (⟨k % 124, Nat.mod_lt _ (by decide)⟩ : Cid))).toFinset

def lookupColor (c : Cid) (e : Letter) (er ec : Bool) : Option Cid :=
  let shift := 7*(4*code e + 2*er.toNat + ec.toNat)
  let k := (((colorRows[c.val]?).getD 0) >>> shift) % 128
  if k=0 then none else some ⟨(k-1) % 124, Nat.mod_lt _ (by decide)⟩

def transition (i : State) (e : Letter) : Option State :=
  let k := (((dfaRows[i.val]?).getD 0) >>> (9*code e)) % 512
  if k=0 then none else some ⟨(k-1) % 370, Nat.mod_lt _ (by decide)⟩

def imageColor (q : Option Cid) : Finset Cid :=
  match q with
  | none => ∅
  | some c => {c}

def outputColors (i : State) (e : Letter) : Finset Cid :=
  (colors i).biUnion fun c => (Finset.univ : Finset Bool).biUnion fun er =>
    (Finset.univ : Finset Bool).biUnion fun ec => imageColor (lookupColor c e er ec)

def represented (s : Option State) : Finset Cid :=
  match s with
  | none => ∅
  | some i => colors i

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Each of the four surplus choices agrees with the concrete mathematical
transition, including failure on an unavailable endpoint or missed rank. -/
theorem check_color : ∀ (c : Cid) (e : Letter) (er ec : Bool),
    advance (color c) (markOdd c) e er ec = (lookupColor c e er ec).map color := by
  decide +kernel

theorem check_parity : ∀ (i : State) (c : Cid), c ∈ colors i → markOdd c = nextOdd i := by
  decide +kernel

theorem check_closure : ∀ (i : State) (e : Letter),
    outputColors i e = represented (transition i e) := by decide +kernel

theorem check_clock : ∀ (i : State) (e : Letter),
    ((transition i e).map nextOdd).getD (!nextOdd i) = !nextOdd i := by decide +kernel

theorem check_final : ∀ i : State,
    (∃ c ∈ colors i, color c = finalMark ∧ nextOdd i = false) ↔ accepting i = 1 := by
  decide +kernel

theorem parity_flips {i d : State} {e : Letter} (h : transition i e = some d) :
    nextOdd d = !nextOdd i := by simpa [h] using check_clock i e

private theorem mem_imageColor {q : Option Cid} {d : Cid} :
    d ∈ imageColor q ↔ q = some d := by
  cases q <;> simp [imageColor, eq_comm]

private theorem mem_outputColors {i : State} {e : Letter} {d : Cid} :
    d ∈ outputColors i e ↔ ∃ c ∈ colors i, ∃ er ec : Bool, lookupColor c e er ec = some d := by
  simp only [outputColors, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_imageColor]

def accepts (i : State) : List Letter → Prop
  | [] => accepting i = 1
  | e :: es => ∃ d, transition i e = some d ∧ accepts d es

/-- Exact determinization of the surplus-witness automaton. -/
theorem correct (word : List Letter) (i : State) :
    (∃ c ∈ colors i, acceptsFrom (color c) (nextOdd i) word) ↔ accepts i word := by
  induction word generalizing i with
  | nil => exact check_final i
  | cons e w ih =>
    constructor
    · rintro ⟨c, hc, er, ec, m, hm, hw⟩
      have ht := check_color c e er ec
      rw [check_parity i c hc] at ht
      cases hq : lookupColor c e er ec with
      | none => simp [hm, hq] at ht
      | some j =>
        have hj : m = color j := Option.some.inj (hm.symm.trans (by simpa [hq] using ht))
        have hc' := mem_outputColors.mpr ⟨c, hc, er, ec, hq⟩
        rw [check_closure] at hc'
        cases hd : transition i e with
        | none => simp [hd, represented] at hc'
        | some d =>
          refine ⟨d, hd, (ih d).mp ⟨j, ?_, ?_⟩⟩
          · simpa [hd, represented] using hc'
          · rw [← hj, parity_flips hd]
            exact hw
    · rintro ⟨d, hd, hw⟩
      obtain ⟨j, hj, hw'⟩ := (ih d).mpr hw
      have ho : j ∈ outputColors i e := by
        rw [check_closure, hd]
        exact hj
      obtain ⟨c, hc, er, ec, hq⟩ := mem_outputColors.mp ho
      refine ⟨c, hc, er, ec, color j, ?_, ?_⟩
      · simpa [check_parity i c hc, hq] using check_color c e er ec
      · simpa [parity_flips hd] using hw'

theorem recognizes_iff (w : List Letter) : Recognized w ↔ accepts 0 w := by
  have hzero : colors 0 = {0} := by decide +kernel
  have hstart : color 0 = start := by decide +kernel
  have hpar : nextOdd 0 = true := by decide +kernel
  simpa [Recognized, hzero, hstart, hpar] using correct w 0

end OeisA271648.Closure

/- Source module PackedValues. -/

namespace OeisA271648.Transfer

/-- Low four bits give the outdegree; each subsequent 14-bit field gives a
9-bit destination and a 5-bit event multiplicity. -/
def packedRows : Array Nat := #[
  0x8082012,0x8102032,0x209082020708182055,0x82c20a2,0x210083c20e083420c5,0x2130848211084020c5,0x21a2064218085c21608542147,0x21b084c210083820c5,0x21c0848210083c20c5,0x8742102,0x21e1,0x2220884220087c2035,
  0x2250890223087c2035,0x22c20ac22a08a4228089c2267,0x22d0894221087c2035,0x22e0890222087c2035,0x8bc2032,0x8e023708d823508d023308c823108c022ba,0x23b08e823908902035,0x23e08f423c08942035,0x441110023f20ac2265,0x93424c112c24a1124848091c2460914244090c242c,0x93844120ac22908a02266,0x4520944250093c43810ac2297,
  0x94c44008b082b08a82266,0x25408ac22508902035,0x258115c256095443608b042b7,0x968259096025510d823308b042b8,0x97025b094424f10e023710ac2298,0x260097c25e09742095,0x20a1,0x262098420a3,0x8631,0x98820a2,0x98420a2,0x998265099026309882616,
  0x268099c261082c20a5,0x26a09a4262082c20a5,0x46c11ac8633,0x126d1,0x11b08632,0x11b0264118c4614,0x11ac8632,0x26e098c262098420a5,0x11ac265118c4624,0x265118c4623,0x264118c4613,0x210083c20e083420c5,
  0x9b026b0998265099026309882618,0x9c427009bc86d11944646,0x9d827509d027309c8268099c2660990261a,0x26c0998265099026309882617,0x9ec27a09e427809dc26a09a42660994262a,0x9f427c102c20a4,0x26a09a4262082c20a5,0x26b0998265099026309882617,0x268099c261082c20a5,0x27f09f8267084020f5,0x4850a102830a082810a0020e083420c9,0x210083c20e083420c5,
  0x2870a18269084020e5,0x28d123028b0a282890a2020f083420c9,0x210083c20e083420c5,0x224048f123826d11b046b6,0x2920a4446e09ac264118c4617,0x2940a4c46e09b0265118c4627,0x6961a5526d3,0x20971,0x1a5926d2,0x1a5826f31b46644,0x1a5848e19b4c6b4,0x1a5526d2,
  0x29809b446c11ac8635,0x29809b446c09ac264118c4617,0x1a5427031b46654,0x29809b426c11ac265118c4627,0xa6026d09b026b099826509902630988261a,0x1a5448f19b4c6c4,0x48f19b4c6c3,0x46c09ac264118c4615,0x126448f09bc46d21b02646,0x27409cc27211a046709904617,0xa682940a4c26e09b026609942630988261a,0x48e19b4c6b3,
  0xa7c29e0a7429c0a6c26a09a4268099c20ba,0x26c11ac265118c4625,0x128048e09c046d21ac2656,0xa842920a4426e09ac26609902630988261a,0x27a09e027711a846909944627,0x27031b46653,0x9b0265118c4624,0x26f31b46643,0x9ac264118c4614,0x2130848211084020c5,0x21a2064218085c21608542147,0x21b084c210083820c5,
  0x21c0848210083c20c5,0x2a30a8821e3,0x2a50a9021e3,0x2a61,0x2a90aa02a7128c4a25,0x2ac0aac2aa12944a45,0x2ae0ab441e3,0x2b00abc2a208882035,0x4b60ad42b40acc2b20ac4221088021f9,0x2b80adc2a408842035,0x2be12f42bc0aec2ba0ae4222088021f9,0x2c00afc4a63,
  0x2c20b044a63,0x2c31,0xb202c70b182c50b102a50a902a30a8821ea,0x2cc0b2c2ca0b246a91aa06a77,0x2d00b3c2ce0b346ac1aac6aa7,0x2d40b4c2d20b442ad0a942a40a8c2a29,0x4d60b548b612d42a75,0xb784dd0b702db0b682d90b602d712d04b312c84b1c,0x2e10b802df12c04af0aa44a27,0x4e70b982e50b902e30b88221088021f9,0x2e90ba02ad08882035,0x4eb0ba88bd12ec2aa5,
  0xbcc2f20bc44f00bbc2ee0bb42ec12f84bc12e84b9c,0x2f80bdc2f60bd42f4139c222088021f9,0x2fb0be82f912e04b70ab04a47,0x2fd0bf02ad08842035,0x2fe0ab422508902035,0x3040c0c3020c043000bfc2e710ac21f9,0xc243080c1c3060c142b60ad022e089021fa,0x30b0c282b008bc2035,0x30e143430c12d82b108b042b7,0x31714589150c503130c483110c4030f08a4228089c226d,0x3180c384b60ad02b30ac422d088421f9,0xc683190c243070c142b60ad0224088c21fa,
  0x31b14344b60ad42b110ac22a7,0x31c0ad82b008942035,0xc843200c7c31e0c742be0af422d089421fa,0x3230c882b808bc2035,0x5260c9432412f42b910ac2297,0x32f14b832d24b032b0ca83290ca032708b022a089c226d,0x33014984bd0aec2b910ac2287,0x3310c942be12f42bc0ae422e088821f9,0x3320af42b808902035,0xcd03330c843200c742be0af4225088c21fa,0x3370cd83351b006bf5,0x33a0ce43381b086c15,
  0x33c0cec8a63,0x33e0cf44c8131c2bf0aa44a27,0x15103430d083410d0033f13184c513102a80a9c4a3c,0x3460d144c813182c10ab04a47,0xd3054b0d283490d20347131c4c513102ab0aa84a5c,0x34e0d346c33,0x3500d3c6c33,0x3511,0xd583550d503530d484c213044c012fc8a6a,0xd643580d5c2a6128c4a26,0xd7435c0d6c35a0ad82ae0ab42a30a8821ea,0xd8035f0d782c80b102be0af42b60ad021fa,
  0xd9c9660d943640d8c3620d842bb0ae82b90ad42b20ac4220e,0xda03600b202c60b102b70ad82b30a90221a,0xda435f0b202c70b102bd0af02af0a88222a,0x36a0b202b80ac02035,0xdb436c0dac2a612944a46,0xdc43700dbc36e0af42ae0ab42a50a9021ea,0x98420a2,0x4631,0x98820a2,0x4631,0x2631,0x11ac8632,
  0x66d1,0x9904612,0x11b08632,0x66d1,0x9944622,0x262098420a3,0x6631,0x264098c4613,0x268099c261082c20a5,0x26c11ac8633,0xc6d1,0x9b04632,
  0x9b0264098c4614,0x11ac8632,0x26e098c262098420a5,0x265098c4623,0x26a09a4262082c20a5,0x46c09ac8633,0xc6d1,0x11b08632,0x9ac4632,0x26e098c262098420a5,0x9ac265098c4624,0x9ac4632,
  0x46d1,0x9b04632,0x46d1,0x26d1,0x26c09ac6633,0x86d1,0x9b04632,0x9ac4632,0x26e098c262098420a5,0x1a5526d2,0x8971,0x9bc6642,
  0x1238c6b2,0x1a5926d2,0x8971,0x9c06652,0x123cc6c2,0x46c11ac8633,0xa6d1,0x264118c4613,0x265118c4623,0x48e09b4c6b3,0x2920a4446e09ac264118c4617,0x2961a5526d3,
  0x10971,0xa5866d2,0xa5826f11b46644,0xa5848e09b4c6b4,0x1a5526d2,0x29809b446c11ac8635,0x29809b446c09ac264118c4617,0x9ac264118c4614,0x26f11b46643,0x27409cc27211a046709904617,0x46c11ac8633,0xe6d1,
  0x9b06632,0x9b0264118c4614,0x11ac265118c4624,0x26e098c262098420a5,0x264118c4613,0x268099c261082c20a5,0x48f09b4c6c3,0x2940a4c46e09b0265118c4627,0x6960a5526d3,0x10971,0x1a5926d2,0xa5466d2,
  0x29809b446c11ac8635,0xa5427011b46654,0x29809b426c11ac265118c4627,0xa5448f09b4c6c4,0x46c11ac8633,0xe6d1,0x11b0264118c4614,0x9ac6632,0x9ac265118c4624,0x9b0265118c4624,0x27011b46653,0x27a09e027711a846909944627,
  0x265118c4623,0x26a09a4262082c20a5,0x998265099026309882616,0x46c11ac8633,0x106d1,0x9b08632,0x11b0264118c4614,0x9ac8632,0x11ac265118c4624,0x26c09ac264118c4615,0x26f21b46643,0x27409cc27211a046709904617,
  0x9ac264118c4614,0x268099c261082c20a5,0x27f09f8267084020f5,0x4850a102830a082810a0020e083420c9,0x124028f123826d09b086b6,0x2920a4446e09ac264118c4617,0x2940a4c46e09b0265118c4627,0x4961a5526d3,0x18971,0x1258c6d2,0x125826f21b46644,0x125848e11b4c6b4,
  0x1a5526d2,0x29809b446c11ac8635,0x29809b446c09ac264118c4617,0x1a5428f31b466c4,0x28f19b466c3,0xa6428f09bc46d11b04646,0xa682940a4c26e09b026609942630988261a,0x48e11b4c6b3,0xa7c29e0a7429c0a6c26a09a4268099c20ba,0x26c09ac265118c4625,0x27021b46653,0x9b0265118c4624,
  0x27a09e027711a846909944627,0x26a09a4262082c20a5,0x2870a18269084020e5,0x28d123028b0a282890a2020f083420c9,0x124048f0a3826d21b026b6,0x2920a4446e09ac264118c4617,0x2940a4c46e09b0265118c4627,0x696125526d3,0x18971,0x1a5926d2,0x1a5828e31b466b4,0x1254c6d2,
  0x29809b446c11ac8635,0x125427021b46654,0x29809b426c11ac265118c4627,0x125448f11b4c6c4,0x48f11b4c6c3,0x28e19b466b3,0xa7c29e0a7429c0a6c26a09a4268099c20ba,0xa8028e09c046d11ac4656,0xa842920a4426e09ac26609902630988261a,0x1254c6d2,0x6971,0xa3866b2,
  0x1258c6d2,0x6971,0xa3c66c2,0x26c09ac6633,0x66d1,0x28e09b466b3,0x2920a4446e09ac264118c4617,0x2961254e6d3,0xc971,0xa5866d2,0xa5828e11b466b4,0x1254c6d2,
  0x29809b446c11ac8635,0x28f09b466c3,0x2940a4c46e09b0265118c4627,0x4960a54e6d3,0xc971,0x1258c6d2,0xa5466d2,0x29809b446c11ac8635,0xa5428f11b466c4,0xa5466d2,0x4971,0xa5866d2,
  0x4971,0x2971,0x2960a54a6d3,0x8971,0xa5866d2,0xa5466d2,0x29809b446c11ac8635,0x26c11ac8633,0x86d1,0x264098c4613,0x26c11ac8633,0xa6d1,
  0x9b0264098c4614,0x9ac6632,0xa4028f0a3826d11b046b6,0x2920a4446e09ac264118c4617,0x2940a4c46e09b0265118c4627,0x496125506d3,0x12971,0x1258c6d2,0x125828e21b466b4,0x1254c6d2,0x29809b446c11ac8635,0x125428f21b466c4,
  0x28f11b466c3,0x28e11b466b3,0xa7c29e0a7429c0a6c26a09a4268099c20ba,0x46c09ac8633,0x86d1,0x265098c4623,0x46c09ac8633,0xa6d1,0x9b06632,0x9ac265098c4624
]

/-- Each block packs 16 consecutive nonnegative integer coordinates in 20-bit fields. -/
def layerBits : Array (Array Nat) := #[
  #[0x100000000000000000000000000000000000000000000000000,0x1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x1000010000100000000010000100001000000000000000,0x1000010000000000000000000000000000000000000000000000000000000000000000000000,0x1000000000000000000010000000000000000000000000000010000100000000010000100000,0x10000000001000010000000001000010000000001000010000000000000000000000000,0x0,0x1000000000100000000000000000000000000000000000000000000000000000000000000000,0x1,0x0,0x0,0x0,0x100000000000000000000000000000000000000000000100000000010000000000,0x100000000000000000000000010000000001000000000000000000000000000001,0x10000000000000000000000000000000000000000,0x0,0x1000000000100000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000000000000,0x100001000000000000000000000000000000000000000000000,0x0,0x10000100000,0x0,0x0,0x0,0x0,0x0],
  #[0x4000040000400004000040000100000000000000000000000000000000000000040000200000,0x400004000040000400004000040000400004000000000400004000040000400002,0x0,0x0,0x0,0x0,0x40000000000000000000400004000040000400003000020000200000000020000200000,0x4000040000400004000040000400004000000000400004000040000400000000040000300000,0x400004000040000400000000040000400004000040000400004000040000000004,0x4000040000400000000040000400002000000000000000000000000000004000000000400000,0x400002,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x6000120001200024000120001200005000000000000006,0x5000010000000000000000000000000000000000000000000000000000000000000000000000,0x120000600006000060000900000000060000000000000000000f0000f0000b000030000300000,0x1200024000120001200024000120000f0000b0000f000110001f0000b0001f0000b0000b,0x600000000000000b000060000600006000000000000000000060000000000000000001200012,0x120002400012000060000600006000060001e0001500006000060002400000000150001e00006,0x12,0x0,0x0,0x0,0x6000000000500006000000000000006000000000000000000000000300000000030000000000,0x600009000000000000000000000000f000060000900000000060000000000000000000f,0x6000000000000000000060000000000000090000000000000000000000000000000000000000,0x6000060000000000000000000600000000000000000012000000000600006000000000000000,0x12000000000f000060000900006000060000000000000000001e00006,0xb0000f000060001e0000600006000060000000006000000000000000000060000600000,0x12000120000000024000120000f000060001e00006000060000600000000060000000000,0x6000060000600024000000001500006000000000000006000000000000000000060000000000,0x60000600000000000000000000000000000000012000120000000024000120000f0001e,0x120000000000000000000000000000000000000000000000001500006000240000000000,0x12000000000000000000000000000000,0x12000000000000006000000000000006000000000000000000000000000000000000000000000,0x600000000000002400000000000000000000000000000000000000000000000012,0x600000],
  #[0x22000220003000033000100000100000000000000000000000000000000000000600001700000,0x6000071000710008a000500004e0008a0004e0002f0006c0005c0005c000a200017,0x0,0x0,0x0,0x0,0x180001000000000000000000020000200002000020000070000c0000c00000000040000400000,0x5c000680002c00033000220006000026000180004800022000260006000018000480001700018,0x7c00050000380004800018000600005c0006800050000480007c000380001800060,0x5000030000300000000050000180000c000000000000000000000000000030000000003000000,0x180000c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x7700139001390038b001a4000be00011000000000000077,0x9000010000000000000000000000000000000000000000000000000000000000000000000000,0xbe000140001400014000190000000014000000000000000000550005500027000050000500000,0xbe002990011d000be002990011d000550002700055000800015f000270015f0007700027,0x14000000000000027000140003c000140000000000000000003c0000000000000000006400064,0x1390038b001a4000140003c000140003c00154000730003c00014001900000000073001540003c,0x139,0x0,0x0,0x0,0x14000000000900014000000000000014000000000000000000000000500000000050000000000,0x140001900000000000000000000000550001400019000000001400000000000000000055,0x3c0000000000000000003c0000000000000190000000000000000000000000000000000000000,0x14000140000000000000000003c00000000000000000064000000001400014000000000000000,0x64000000005500014000190001400014000000000000000001540003c,0x270005500014001540003c00014000140000000014000000000000000000140003c00000,0x640006400000002990011d0005500014001540003c000140001400000000140000000000,0x140003c000140019000000000730003c0000000000000140000000000000000003c0000000000,0x140003c000000000000000000000000000000000640006400000002990011d0005500154,0x64000000000000000000000000000000000000000000000000730003c001900000000000,0x64000000000000000000000000000000,0x64000000000000014000000000000014000000000000000000000000000000000000000000000,0x1400000000000019000000000000000000000000000000000000000000000000064,0x1400000],
  #[0x88000880008c000eb00024000010000000000000000000000000000000000000818000cf00000,0x818002cf002cf0037a00264001400037a00140000ef001f4004da004da004ed000cf,0x0,0x0,0x0,0x0,0x7800024000000000000000000540008400054000840000b0001e0001e00000000060000600000,0x4da002ac0007c000eb000880029400068000780012c000880006800294000780012c0003b00078,0x31e00264000cc0012c00078001a4004da002ac002640012c0031e000cc00078001a4,0x264000b4000b400000001440003c0001e0000000000000000000000000000b400000000b400000,0x3c0001e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x8e7009eb009eb015e70105b00356000250000000000008e7,0xd000010000000000000000000000000000000000000000000000000000000000000000000000,0x3560002a0002a0002a00031000000002a000000000000000001030010300053000070000700000,0x35600df9009610035600df900961001030005300103001b00062f000530062f001a300053,0x2a0000000000000530002a000d20002a000000000000000000d20000000000000000012600126,0x9eb015e70105b0002a000d20002a000d20061200149000d20002a006e4000000014900612000d2,0x9eb,0x0,0x0,0x0,0x2a000000000d0002a00000000000002a000000000000000000000000700000000070000000000,0x2a0003100000000000000000000001030002a00031000000002a00000000000000000103,0xd2000000000000000000d20000000000000310000000000000000000000000000000000000000,0x2a0002a000000000000000000d200000000000000000126000000002a0002a000000000000000,0x12600000001030002a000310002a0002a00000000000000000612000d2,0x53001030002a00612000d20002a0002a000000002a0000000000000000002a000d200000,0x126001260000000df900961001030002a00612000d20002a0002a000000002a0000000000,0x2a000d20002a006e40000000149000d200000000000002a000000000000000000d20000000000,0x2a000d200000000000000000000000000000000126001260000000df9009610010300612,0x12600000000000000000000000000000000000000000000000149000d2006e40000000000,0x126000000000000000000000000000000,0x12600000000000002a00000000000002a000000000000000000000000000000000000000000000,0x2a0000000000006e400000000000000000000000000000000000000000000000126,0x2a00000]
]

def jetBits : Array (Array Nat) := #[
  #[0x8e7009eb009eb015e70105b00356000250000000000008e7,0xd000010000000000000000000000000000000000000000000000000000000000000000000000,0x3560002a0002a0002a00031000000002a000000000000000001030010300053000070000700000,0x35600df9009610035600df900961001030005300103001b00062f000530062f001a300053,0x2a0000000000000530002a000d20002a000000000000000000d20000000000000000012600126,0x9eb015e70105b0002a000d20002a000d20061200149000d20002a006e4000000014900612000d2,0x9eb,0x0,0x0,0x0,0x2a000000000d0002a00000000000002a000000000000000000000000700000000070000000000,0x2a0003100000000000000000000001030002a00031000000002a00000000000000000103,0xd2000000000000000000d20000000000000310000000000000000000000000000000000000000,0x2a0002a000000000000000000d200000000000000000126000000002a0002a000000000000000,0x12600000001030002a000310002a0002a00000000000000000612000d2,0x53001030002a00612000d20002a0002a000000002a0000000000000000002a000d200000,0x126001260000000df900961001030002a00612000d20002a0002a000000002a0000000000,0x2a000d20002a006e40000000149000d200000000000002a000000000000000000d20000000000,0x2a000d200000000000000000000000000000000126001260000000df9009610010300612,0x12600000000000000000000000000000000000000000000000149000d2006e40000000000,0x126000000000000000000000000000000,0x12600000000000002a00000000000002a000000000000000000000000000000000000000000000,0x2a0000000000006e400000000000000000000000000000000000000000000000126,0x2a00000],
  #[0x3d930237602376035ec0403c006940001c000000000003d93,0x4000000000000000000000000000000000000000000000000000000000000000000000000000,0x6940001e0001e0001e00020000000001e00000000000000000146001460003c000020000200000,0x69401f58022880069401f5802288001460003c001460025000c500003c00c500024c0003c,0x1e00000000000003c0001e001260001e000000000000000001260000000000000000016200162,0x2376035ec0403c0001e001260001e0012600c360017e001260001e00d5c000000017e00c3600126,0x2376,0x0,0x0,0x0,0x1e00000000040001e00000000000001e000000000000000000000000200000000020000000000,0x1e0002000000000000000000000001460001e00020000000001e00000000000000000146,0x126000000000000000001260000000000000200000000000000000000000000000000000000000,0x1e0001e0000000000000000012600000000000000000162000000001e0001e000000000000000,0x16200000001460001e000200001e0001e00000000000000000c3600126,0x3c001460001e00c36001260001e0001e000000001e0000000000000000001e0012600000,0x162001620000001f5802288001460001e00c36001260001e0001e000000001e0000000000,0x1e001260001e00d5c000000017e0012600000000000001e000000000000000001260000000000,0x1e0012600000000000000000000000000000000162001620000001f58022880014600c36,0x1620000000000000000000000000000000000000000000000017e0012600d5c0000000000,0x162000000000000000000000000000000,0x16200000000000001e00000000000001e000000000000000000000000000000000000000000000,0x1e000000000000d5c00000000000000000000000000000000000000000000000162,0x1e00000],
  #[0xc3c40423c0423c0413007da4006cc0000800000000000c3c4,0x0,0x6cc000080000800008000080000000008000000000000000000c8000c800010000000000000000,0x6cc023880418c006cc023880418c000c800010000c80018000cf00001000cf00018000010,0x800000000000001000008000c000008000000000000000000c0000000000000000000d0000d0,0x423c0413007da400008000c000008000c000ce8000d8000c00000800da800000000d800ce8000c0,0x423c,0x0,0x0,0x0,0x8000000000000008000000000000008000000000000000000000000000000000000000000000,0x80000800000000000000000000000c800008000080000000008000000000000000000c8,0xc0000000000000000000c00000000000000080000000000000000000000000000000000000000,0x800008000000000000000000c0000000000000000000d0000000000800008000000000000000,0xd000000000c80000800008000080000800000000000000000ce8000c0,0x10000c80000800ce8000c00000800008000000000800000000000000000008000c000000,0xd0000d000000023880418c000c80000800ce8000c0000080000800000000080000000000,0x8000c00000800da800000000d8000c0000000000000008000000000000000000c00000000000,0x8000c0000000000000000000000000000000000d0000d000000023880418c000c800ce8,0xd0000000000000000000000000000000000000000000000000d8000c000da80000000000,0xd0000000000000000000000000000000,0xd0000000000000008000000000000008000000000000000000000000000000000000000000000,0x8000000000000da8000000000000000000000000000000000000000000000000d0,0x800000],
  #[0x14a200433804338026a0082e00039000000000000000014a20,0x0,0x390000000000000000000000000000000000000000000000000300003000000000000000000000,0x390014100430800390014100430800030000000003000060006f000000006f00006000000,0x3000000000000000000000000300000000000000000003000030,0x4338026a0082e000000000300000000030006f0000300003000000007200000000030006f000030,0x4338,0x0,0x0,0x0,0x0,0x300000000000000000000000000000000000000030,0x30000000000000000000300000000000000000000000000000000000000000000000000000000,0x3000000000000000000030000000000000000000000000000000,0x30000000003000000000000000000000000000000000000006f000030,0x3000000006f00003000000000000000000000000000000000000000000003000000,0x30000300000001410043080003000000006f000030000000000000000000000000000000,0x300000000720000000003000030000000000000000000000000000000000300000000000,0x30000000000000000000000000000000000300003000000014100430800030006f0,0x300000000000000000000000000000000000000000000000003000030007200000000000,0x30000000000000000000000000000000,0x30000000000000000000000000000000000000000000000000000000000000000000000000000,0x72000000000000000000000000000000000000000000000000030,0x0],
  #[0x13380023400234000900045c0000c000000000000000013380,0x0,0xc0000000000000000000000000000000000000000000000000000000000000000000000000000,0xc00048002340000c00048002340000000000000000000000018000000001800000000000,0x0,0x234000900045c000000000000000000000001800000000000000000018000000000000018000000,0x2340,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x18000000,0x1800000000000000000000000000000000000000000000000000000000,0x4800234000000000000018000000000000000000000000000000000000,0x180000000000000000000000000000000000000000000000000000000000000,0x480023400000000180,0x1800000000000,0x0,0x0,0x18000000000000000000000000000000000000000000000000000,0x0],
  #[0x960000780007800000000f000000000000000000000009600,0x0,0x0,0x780000000000000780000000000000000000000000000000000000000000000,0x0,0x7800000000f0000000000000000000000000000000000000000000000000000000000000000000,0x780,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x78000000000000000000000000000000000000000000000000000,0x0,0x7800000000000,0x0,0x0,0x0,0x0,0x0],
  #[0x1e00000000000000000000000000000000000000000001e00,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

def halfBits : Array (Array Nat) := #[
  #[0x16600166001180028b000400000100000000000000000000000000000000000042ff0037b00000,0x42ff00a1d00a1d00c32009400033a00c320033a0029f0055c01bd801bd8012e10037b,0x0,0x0,0x0,0x0,0x15000040000000000000000000a000160000a0001600000f000380003800000000080000800000,0x1bd8009d0000f40028b00166009a0000ca001500031000166000ca009a000150003100006f00150,0xb1800940001f000310001500046001bd8009d0009400031000b18001f00015000460,0x940001c0001c0000000034000070000380000000000000000000000000001c000000001c000000,0x7000038,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x18600186000bc002e80002400000000000000000000000000000000000000000faa7006b000000,0xfaa7010be010be01360010240036201360003620030000608049d6049d60209c006b0,0x0,0x0,0x0,0x0,0x180000240000000000000000006400184000640018400004000220002200000000020000200000,0x49d601084000a0002e8001860106400082001800034400186000820106400180003440004400180,0x120201024001e40034400180004c4049d601084010240034401202001e400180004c4,0x1024001c4001c4000000036400044000220000000000000000000000000001c400000001c400000,0x4400022,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0xd8000d800030001a800008000000000000000000000000000000000000000020710006d400000,0x2071000f7000f700110800f48001c801108001c8001b00036006cb006cb001ea8006d4,0x0,0x0,0x0,0x0,0xd80000800000000000000000018000d800018000d800000000080000800000000000000000000,0x6cb000f6000028001a8000d800f5800020000d8001c0000d80002000f58000d8001c000010000d8,0x103800f48000f0001c0000d80029806cb000f6000f48001c001038000f0000d800298,0xf48000e8000e800000001c800010000080000000000000000000000000000e800000000e800000,0x1000008,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x3000030000000006000000000000000000000000000000000000000000000027a100039000000,0x27a100078000780007e00078000060007e00006000060000c005ad805ad800f0000390,0x0,0x0,0x0,0x0,0x30000000000000000000000000000030000000003000000000000000000000000000000000000,0x5ad8007800000000060000300078000000000300006000030000000078000030000600000000030,0x7b0007800003000060000300009005ad8007800078000060007b0000300003000090,0x780000300003000000000600000000000000000000000000000000000000030000000003000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x1c8c0000c000000,0x1c8c0001800018000180001800000000180000000000000000028800288000300000c0,0x0,0x0,0x0,0x0,0x0,0x2880001800000000000000000018000000000000000000000000000018000000000000000000000,0x18000180000000000000000000000288000180001800000000180000000000000000,0x180000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0xb4000000000000,0xb40000000000000000000000000000000000000000000000000780007800000000000,0x0,0x0,0x0,0x0,0x0,0x780000000000000000000000000000000000000000000000000000000000000000000000000000,0x78000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x1e000000000000,0x1e0000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
  #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
]

end OeisA271648.Transfer

/- Source module TransferOps. -/

namespace OeisA271648.Transfer

abbrev State := Fin 370
abbrev Vec := State → ℤ

def packedRow (i : State) : Nat := (packedRows[i.val]?).getD 0
def degree (i : State) : Nat := packedRow i % 16

def arc (i : State) (j : Nat) : Nat × Nat :=
  let bits := packedRow i >>> (4+14*j)
  (bits % 512, (bits >>> 9) % 32)

def endpoint (n : Nat) : State := ⟨n % 370, Nat.mod_lt _ (by decide)⟩

/-- The weighted one-letter transition, acting on suffix-count columns. -/
def pull (v : Vec) (i : State) : ℤ :=
  ∑ j ∈ Finset.range (degree i), ((arc i j).2 : ℤ) * v (endpoint (arc i j).1)

/-- Apply the transfer once per remaining letter. -/
def walk : Nat → Vec → Vec
  | 0, v => v
  | k+1, v => walk k (pull v)

theorem pull_add (v u : Vec) : pull (v + u) = pull v + pull u := by
  funext i
  simp [pull, mul_add, Finset.sum_add_distrib]

theorem walk_append (k m : Nat) (v : Vec) : walk (k+m) v = walk k (walk m v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    change walk (k+m) (pull v) = walk k (walk m (pull v))
    exact ih (pull v)

theorem walk_add_vec (k : Nat) (v u : Vec) : walk k (v+u) = walk k v + walk k u := by
  induction k generalizing v u with
  | zero => rfl
  | succ k ih => simp only [walk, pull_add, ih]


def entry (table : Array (Array Nat)) (k : Nat) (i : State) : ℤ :=
  let block := (((table[k]?).getD #[])[i.val / 16]?).getD 0
  ((block >>> (20 * (i.val % 16))) % 1048576 : Nat)

def layer (k : Nat) : Vec := entry layerBits k
def basis (j : Fin 8) : Vec := entry jetBits j.val
def half (j : Fin 8) : Vec := entry halfBits j.val

def nextJet (j : Fin 8) : Fin 8 := ⟨min (j.val+1) 7, by omega⟩

private def sumNat (f : Nat → ℤ) : Nat → ℤ
  | 0 => 0
  | n+1 => sumNat f n + f n

private theorem sumNat_eq (f : Nat → ℤ) (n : Nat) :
    sumNat f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, Finset.sum_range_succ, ih]

def fastPull (v : Vec) (i : State) : ℤ :=
  sumNat (fun j => ((arc i j).2 : ℤ)*v (endpoint (arc i j).1)) (degree i)

theorem fastPull_eq (v : Vec) (i : State) : fastPull v i = pull v i :=
  sumNat_eq _ _

def RowOK (i : State) : Prop :=
  accepting i = layer 0 i ∧
  (∀ k : Fin 7, fastPull (layer k.val) i = layer (k.val+1) i) ∧
  layer 7 i = basis 0 i ∧
  (∀ j : Fin 8, fastPull (basis j) i = half j i) ∧
  (∀ j : Fin 8, fastPull (half j) i = basis j i + basis (nextJet j) i)

instance (i : State) : Decidable (RowOK i) := by unfold RowOK; infer_instance

def blockState (b : Nat) (o : Fin 4) : State := endpoint (4*b+o.val)

end OeisA271648.Transfer

/- Source module WordCount. -/

namespace OeisA271648.Closure

open OeisA271648.Scanner
open OeisA271648.Transfer

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def letterTargets (i : Closure.State) : Multiset Closure.State :=
  (Finset.univ : Finset Letter).val.filterMap (transition i)

def arcTargets (i : Closure.State) : Multiset Closure.State :=
  (Finset.range (degree i)).val.bind fun j =>
    Multiset.replicate (arc i j).2 (endpoint (arc i j).1)

/-- The multiplicity of every destination in each row equals its number of
different letters, including all collisions of distinct letters. -/
theorem correct_weights : ∀ i : Closure.State, letterTargets i = arcTargets i := by
  decide +kernel

def readValue (v : Vec) (s : Option Closure.State) : ℤ := (s.map v).getD 0

private theorem sum_letters (i : Closure.State) (v : Vec) (m : Multiset Letter) :
    ((m.filterMap (transition i)).map v).sum =
      (m.map (fun e => readValue v (transition i e))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons e m ih => cases h : transition i e <;> simp [h, ih, readValue]

private theorem sum_arcs (i : Closure.State) (v : Vec) (m : Multiset Nat) :
    ((m.bind fun j => Multiset.replicate (arc i j).2 (endpoint (arc i j).1)).map v).sum =
      (m.map (fun j => ((arc i j).2 : ℤ) * v (endpoint (arc i j).1))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih => simp [ih, nsmul_eq_mul]

theorem pull_letters (i : Closure.State) (v : Vec) :
    pull v i = ∑ e : Letter, readValue v (transition i e) := by
  have h := congrArg (fun ms : Multiset Closure.State => (ms.map v).sum) (correct_weights i)
  change (((Finset.univ : Finset Letter).val.filterMap (transition i)).map v).sum =
    (((Finset.range (degree i)).val.bind fun j =>
      Multiset.replicate (arc i j).2 (endpoint (arc i j).1)).map v).sum at h
  rw [sum_letters, sum_arcs] at h
  exact h.symm

private def separateHead (n : Nat) : (Fin (n+1) → Letter) ≃ Letter × (Fin n → Letter) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨e,f⟩
    simp

noncomputable def total (n : Nat) (i : Closure.State) : ℤ := by
  classical
  exact ∑ f : Fin n → Letter, if accepts i (List.ofFn f) then 1 else 0

private theorem total_zero (i : Closure.State) : total 0 i = accepting i := by
  classical
  by_cases h : i.val = 10 ∨ i.val = 16 <;> simp [total, accepts, accepting, h]

theorem total_step (n : Nat) (i : Closure.State) :
    total (n+1) i = ∑ e : Letter, readValue (total n) (transition i e) := by
  classical
  let test (p : Letter × (Fin n → Letter)) : ℤ :=
    if accepts i (p.1 :: List.ofFn p.2) then 1 else 0
  unfold total
  rw [Fintype.sum_equiv (separateHead n) _ test (fun f => by
    simp [test, separateHead, List.ofFn_succ])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  cases he : transition i e with
  | none => simp [test, accepts, he, readValue]
  | some j => simp [test, accepts, he, readValue]

theorem total_eq_walk (n : Nat) : total n = walk n accepting := by
  induction n with
  | zero => exact funext total_zero
  | succ n ih =>
    funext i
    rw [total_step, ← pull_letters, ih, show n+1 = 1+n by omega, walk_append]
    rfl

/-- Cardinality of distinct recognized words equals the exact matrix count. -/
theorem countWords_eq_walk (n : Nat) : (countWords n : ℤ) = walk n accepting 0 := by
  classical
  calc
    (countWords n : ℤ) =
        ∑ f : Fin n → Letter, if Recognized (List.ofFn f) then (1:ℤ) else 0 := by
          rw [← Finset.sum_filter]
          simp [countWords]
    _ = total n 0 := by simp only [total, recognizes_iff]
    _ = walk n accepting 0 := congrFun (total_eq_walk n) 0

end OeisA271648.Closure

/- Source module TransferRows0. -/

namespace OeisA271648.Transfer

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row0_local00 : ∀ o : Fin 4, RowOK (blockState (0+0) o) := by
  decide +kernel

private theorem row0_local01 : ∀ o : Fin 4, RowOK (blockState (0+1) o) := by
  decide +kernel

private theorem row0_local02 : ∀ o : Fin 4, RowOK (blockState (0+2) o) := by
  decide +kernel

private theorem row0_local03 : ∀ o : Fin 4, RowOK (blockState (0+3) o) := by
  decide +kernel

private theorem row0_local04 : ∀ o : Fin 4, RowOK (blockState (0+4) o) := by
  decide +kernel

private theorem row0_local05 : ∀ o : Fin 4, RowOK (blockState (0+5) o) := by
  decide +kernel

private theorem row0_local06 : ∀ o : Fin 4, RowOK (blockState (0+6) o) := by
  decide +kernel

private theorem row0_local07 : ∀ o : Fin 4, RowOK (blockState (0+7) o) := by
  decide +kernel

private theorem row0_local08 : ∀ o : Fin 4, RowOK (blockState (0+8) o) := by
  decide +kernel

private theorem row0_local09 : ∀ o : Fin 4, RowOK (blockState (0+9) o) := by
  decide +kernel

private theorem row0_local10 : ∀ o : Fin 4, RowOK (blockState (0+10) o) := by
  decide +kernel

private theorem row0_local11 : ∀ o : Fin 4, RowOK (blockState (0+11) o) := by
  decide +kernel

private theorem row0_local12 : ∀ o : Fin 4, RowOK (blockState (0+12) o) := by
  decide +kernel

private theorem row0_local13 : ∀ o : Fin 4, RowOK (blockState (0+13) o) := by
  decide +kernel

private theorem row0_local14 : ∀ o : Fin 4, RowOK (blockState (0+14) o) := by
  decide +kernel

private theorem row0_local15 : ∀ o : Fin 4, RowOK (blockState (0+15) o) := by
  decide +kernel

private theorem row0_local16 : ∀ o : Fin 4, RowOK (blockState (0+16) o) := by
  decide +kernel

private theorem row0_local17 : ∀ o : Fin 4, RowOK (blockState (0+17) o) := by
  decide +kernel

private theorem row0_local18 : ∀ o : Fin 4, RowOK (blockState (0+18) o) := by
  decide +kernel

private theorem row0_local19 : ∀ o : Fin 4, RowOK (blockState (0+19) o) := by
  decide +kernel

private theorem row0_local20 : ∀ o : Fin 4, RowOK (blockState (0+20) o) := by
  decide +kernel

private theorem row0_local21 : ∀ o : Fin 4, RowOK (blockState (0+21) o) := by
  decide +kernel

private theorem row0_local22 : ∀ o : Fin 4, RowOK (blockState (0+22) o) := by
  decide +kernel

private theorem row0_local23 : ∀ o : Fin 4, RowOK (blockState (0+23) o) := by
  decide +kernel

theorem checkedGroup0 (a : Fin 24) (o : Fin 4) : RowOK (blockState (0+a.val) o) := by
  fin_cases a
  · exact row0_local00 o
  · exact row0_local01 o
  · exact row0_local02 o
  · exact row0_local03 o
  · exact row0_local04 o
  · exact row0_local05 o
  · exact row0_local06 o
  · exact row0_local07 o
  · exact row0_local08 o
  · exact row0_local09 o
  · exact row0_local10 o
  · exact row0_local11 o
  · exact row0_local12 o
  · exact row0_local13 o
  · exact row0_local14 o
  · exact row0_local15 o
  · exact row0_local16 o
  · exact row0_local17 o
  · exact row0_local18 o
  · exact row0_local19 o
  · exact row0_local20 o
  · exact row0_local21 o
  · exact row0_local22 o
  · exact row0_local23 o

end OeisA271648.Transfer

/- Source module TransferRows1. -/

namespace OeisA271648.Transfer

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row1_local00 : ∀ o : Fin 4, RowOK (blockState (24+0) o) := by
  decide +kernel

private theorem row1_local01 : ∀ o : Fin 4, RowOK (blockState (24+1) o) := by
  decide +kernel

private theorem row1_local02 : ∀ o : Fin 4, RowOK (blockState (24+2) o) := by
  decide +kernel

private theorem row1_local03 : ∀ o : Fin 4, RowOK (blockState (24+3) o) := by
  decide +kernel

private theorem row1_local04 : ∀ o : Fin 4, RowOK (blockState (24+4) o) := by
  decide +kernel

private theorem row1_local05 : ∀ o : Fin 4, RowOK (blockState (24+5) o) := by
  decide +kernel

private theorem row1_local06 : ∀ o : Fin 4, RowOK (blockState (24+6) o) := by
  decide +kernel

private theorem row1_local07 : ∀ o : Fin 4, RowOK (blockState (24+7) o) := by
  decide +kernel

private theorem row1_local08 : ∀ o : Fin 4, RowOK (blockState (24+8) o) := by
  decide +kernel

private theorem row1_local09 : ∀ o : Fin 4, RowOK (blockState (24+9) o) := by
  decide +kernel

private theorem row1_local10 : ∀ o : Fin 4, RowOK (blockState (24+10) o) := by
  decide +kernel

private theorem row1_local11 : ∀ o : Fin 4, RowOK (blockState (24+11) o) := by
  decide +kernel

private theorem row1_local12 : ∀ o : Fin 4, RowOK (blockState (24+12) o) := by
  decide +kernel

private theorem row1_local13 : ∀ o : Fin 4, RowOK (blockState (24+13) o) := by
  decide +kernel

private theorem row1_local14 : ∀ o : Fin 4, RowOK (blockState (24+14) o) := by
  decide +kernel

private theorem row1_local15 : ∀ o : Fin 4, RowOK (blockState (24+15) o) := by
  decide +kernel

private theorem row1_local16 : ∀ o : Fin 4, RowOK (blockState (24+16) o) := by
  decide +kernel

private theorem row1_local17 : ∀ o : Fin 4, RowOK (blockState (24+17) o) := by
  decide +kernel

private theorem row1_local18 : ∀ o : Fin 4, RowOK (blockState (24+18) o) := by
  decide +kernel

private theorem row1_local19 : ∀ o : Fin 4, RowOK (blockState (24+19) o) := by
  decide +kernel

private theorem row1_local20 : ∀ o : Fin 4, RowOK (blockState (24+20) o) := by
  decide +kernel

private theorem row1_local21 : ∀ o : Fin 4, RowOK (blockState (24+21) o) := by
  decide +kernel

private theorem row1_local22 : ∀ o : Fin 4, RowOK (blockState (24+22) o) := by
  decide +kernel

private theorem row1_local23 : ∀ o : Fin 4, RowOK (blockState (24+23) o) := by
  decide +kernel

theorem checkedGroup1 (a : Fin 24) (o : Fin 4) : RowOK (blockState (24+a.val) o) := by
  fin_cases a
  · exact row1_local00 o
  · exact row1_local01 o
  · exact row1_local02 o
  · exact row1_local03 o
  · exact row1_local04 o
  · exact row1_local05 o
  · exact row1_local06 o
  · exact row1_local07 o
  · exact row1_local08 o
  · exact row1_local09 o
  · exact row1_local10 o
  · exact row1_local11 o
  · exact row1_local12 o
  · exact row1_local13 o
  · exact row1_local14 o
  · exact row1_local15 o
  · exact row1_local16 o
  · exact row1_local17 o
  · exact row1_local18 o
  · exact row1_local19 o
  · exact row1_local20 o
  · exact row1_local21 o
  · exact row1_local22 o
  · exact row1_local23 o

end OeisA271648.Transfer

/- Source module TransferRows2. -/

namespace OeisA271648.Transfer

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row2_local00 : ∀ o : Fin 4, RowOK (blockState (48+0) o) := by
  decide +kernel

private theorem row2_local01 : ∀ o : Fin 4, RowOK (blockState (48+1) o) := by
  decide +kernel

private theorem row2_local02 : ∀ o : Fin 4, RowOK (blockState (48+2) o) := by
  decide +kernel

private theorem row2_local03 : ∀ o : Fin 4, RowOK (blockState (48+3) o) := by
  decide +kernel

private theorem row2_local04 : ∀ o : Fin 4, RowOK (blockState (48+4) o) := by
  decide +kernel

private theorem row2_local05 : ∀ o : Fin 4, RowOK (blockState (48+5) o) := by
  decide +kernel

private theorem row2_local06 : ∀ o : Fin 4, RowOK (blockState (48+6) o) := by
  decide +kernel

private theorem row2_local07 : ∀ o : Fin 4, RowOK (blockState (48+7) o) := by
  decide +kernel

private theorem row2_local08 : ∀ o : Fin 4, RowOK (blockState (48+8) o) := by
  decide +kernel

private theorem row2_local09 : ∀ o : Fin 4, RowOK (blockState (48+9) o) := by
  decide +kernel

private theorem row2_local10 : ∀ o : Fin 4, RowOK (blockState (48+10) o) := by
  decide +kernel

private theorem row2_local11 : ∀ o : Fin 4, RowOK (blockState (48+11) o) := by
  decide +kernel

private theorem row2_local12 : ∀ o : Fin 4, RowOK (blockState (48+12) o) := by
  decide +kernel

private theorem row2_local13 : ∀ o : Fin 4, RowOK (blockState (48+13) o) := by
  decide +kernel

private theorem row2_local14 : ∀ o : Fin 4, RowOK (blockState (48+14) o) := by
  decide +kernel

private theorem row2_local15 : ∀ o : Fin 4, RowOK (blockState (48+15) o) := by
  decide +kernel

private theorem row2_local16 : ∀ o : Fin 4, RowOK (blockState (48+16) o) := by
  decide +kernel

private theorem row2_local17 : ∀ o : Fin 4, RowOK (blockState (48+17) o) := by
  decide +kernel

private theorem row2_local18 : ∀ o : Fin 4, RowOK (blockState (48+18) o) := by
  decide +kernel

private theorem row2_local19 : ∀ o : Fin 4, RowOK (blockState (48+19) o) := by
  decide +kernel

private theorem row2_local20 : ∀ o : Fin 4, RowOK (blockState (48+20) o) := by
  decide +kernel

private theorem row2_local21 : ∀ o : Fin 4, RowOK (blockState (48+21) o) := by
  decide +kernel

private theorem row2_local22 : ∀ o : Fin 4, RowOK (blockState (48+22) o) := by
  decide +kernel

private theorem row2_local23 : ∀ o : Fin 4, RowOK (blockState (48+23) o) := by
  decide +kernel

theorem checkedGroup2 (a : Fin 24) (o : Fin 4) : RowOK (blockState (48+a.val) o) := by
  fin_cases a
  · exact row2_local00 o
  · exact row2_local01 o
  · exact row2_local02 o
  · exact row2_local03 o
  · exact row2_local04 o
  · exact row2_local05 o
  · exact row2_local06 o
  · exact row2_local07 o
  · exact row2_local08 o
  · exact row2_local09 o
  · exact row2_local10 o
  · exact row2_local11 o
  · exact row2_local12 o
  · exact row2_local13 o
  · exact row2_local14 o
  · exact row2_local15 o
  · exact row2_local16 o
  · exact row2_local17 o
  · exact row2_local18 o
  · exact row2_local19 o
  · exact row2_local20 o
  · exact row2_local21 o
  · exact row2_local22 o
  · exact row2_local23 o

end OeisA271648.Transfer

/- Source module TransferRows3. -/

namespace OeisA271648.Transfer

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row3_local00 : ∀ o : Fin 4, RowOK (blockState (72+0) o) := by
  decide +kernel

private theorem row3_local01 : ∀ o : Fin 4, RowOK (blockState (72+1) o) := by
  decide +kernel

private theorem row3_local02 : ∀ o : Fin 4, RowOK (blockState (72+2) o) := by
  decide +kernel

private theorem row3_local03 : ∀ o : Fin 4, RowOK (blockState (72+3) o) := by
  decide +kernel

private theorem row3_local04 : ∀ o : Fin 4, RowOK (blockState (72+4) o) := by
  decide +kernel

private theorem row3_local05 : ∀ o : Fin 4, RowOK (blockState (72+5) o) := by
  decide +kernel

private theorem row3_local06 : ∀ o : Fin 4, RowOK (blockState (72+6) o) := by
  decide +kernel

private theorem row3_local07 : ∀ o : Fin 4, RowOK (blockState (72+7) o) := by
  decide +kernel

private theorem row3_local08 : ∀ o : Fin 4, RowOK (blockState (72+8) o) := by
  decide +kernel

private theorem row3_local09 : ∀ o : Fin 4, RowOK (blockState (72+9) o) := by
  decide +kernel

private theorem row3_local10 : ∀ o : Fin 4, RowOK (blockState (72+10) o) := by
  decide +kernel

private theorem row3_local11 : ∀ o : Fin 4, RowOK (blockState (72+11) o) := by
  decide +kernel

private theorem row3_local12 : ∀ o : Fin 4, RowOK (blockState (72+12) o) := by
  decide +kernel

private theorem row3_local13 : ∀ o : Fin 4, RowOK (blockState (72+13) o) := by
  decide +kernel

private theorem row3_local14 : ∀ o : Fin 4, RowOK (blockState (72+14) o) := by
  decide +kernel

private theorem row3_local15 : ∀ o : Fin 4, RowOK (blockState (72+15) o) := by
  decide +kernel

private theorem row3_local16 : ∀ o : Fin 4, RowOK (blockState (72+16) o) := by
  decide +kernel

private theorem row3_local17 : ∀ o : Fin 4, RowOK (blockState (72+17) o) := by
  decide +kernel

private theorem row3_local18 : ∀ o : Fin 4, RowOK (blockState (72+18) o) := by
  decide +kernel

private theorem row3_local19 : ∀ o : Fin 4, RowOK (blockState (72+19) o) := by
  decide +kernel

private theorem row3_local20 : ∀ o : Fin 4, RowOK (blockState (72+20) o) := by
  decide +kernel

private theorem row3_local21 : ∀ o : Fin 4, RowOK (blockState (72+21) o) := by
  decide +kernel

private theorem row3_local22 : ∀ o : Fin 4, RowOK (blockState (72+22) o) := by
  decide +kernel

private theorem row3_local23 : ∀ o : Fin 4, RowOK (blockState (72+23) o) := by
  decide +kernel

theorem checkedGroup3 (a : Fin 24) (o : Fin 4) : RowOK (blockState (72+a.val) o) := by
  fin_cases a
  · exact row3_local00 o
  · exact row3_local01 o
  · exact row3_local02 o
  · exact row3_local03 o
  · exact row3_local04 o
  · exact row3_local05 o
  · exact row3_local06 o
  · exact row3_local07 o
  · exact row3_local08 o
  · exact row3_local09 o
  · exact row3_local10 o
  · exact row3_local11 o
  · exact row3_local12 o
  · exact row3_local13 o
  · exact row3_local14 o
  · exact row3_local15 o
  · exact row3_local16 o
  · exact row3_local17 o
  · exact row3_local18 o
  · exact row3_local19 o
  · exact row3_local20 o
  · exact row3_local21 o
  · exact row3_local22 o
  · exact row3_local23 o

end OeisA271648.Transfer

/- Source module TransferCertificate. -/

namespace OeisA271648.Transfer

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem combineIndex : ∀ i : State,
    (4 * (24 * (i.val/96) + (i.val/4)%24) + i.val%4) % 370 = i.val := by
  decide +kernel

private theorem checked (i : State) : RowOK i := by
  have groups (g : Fin 4) (a : Fin 24) (o : Fin 4) :
      RowOK (blockState (24*g.val+a.val) o) := by
    fin_cases g
    · exact checkedGroup0 a o
    · exact checkedGroup1 a o
    · exact checkedGroup2 a o
    · exact checkedGroup3 a o
  let g : Fin 4 := ⟨i.val/96, by omega⟩
  let a : Fin 24 := ⟨(i.val/4)%24, by omega⟩
  let o : Fin 4 := ⟨i.val%4, by omega⟩
  have he : blockState (24*g.val+a.val) o = i := by
    apply Fin.ext
    exact combineIndex i
  exact he ▸ groups g a o

private theorem layer_zero (i : State) : accepting i = layer 0 i := (checked i).1

private theorem layer_step (k : Fin 7) (i : State) :
    pull (layer k.val) i = layer (k.val+1) i := by
  rw [← fastPull_eq]
  exact (checked i).2.1 k

private theorem basis_zero (i : State) : layer 7 i = basis 0 i := (checked i).2.2.1

private theorem first_half (j : Fin 8) (i : State) :
    pull (basis j) i = half j i := by
  rw [← fastPull_eq]
  exact (checked i).2.2.2.1 j

private theorem second_half (j : Fin 8) (i : State) :
    pull (half j) i = basis j i + basis (nextJet j) i := by
  rw [← fastPull_eq]
  exact (checked i).2.2.2.2 j

theorem initial_walk : walk 7 accepting = basis 0 := by
  have h : ∀ k : Nat, k ≤ 7 → walk k accepting = layer k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact funext layer_zero
    | succ k ih =>
      intro hk
      rw [show k+1 = 1+k by omega, walk_append, ih (by omega)]
      funext i
      change pull (layer k) i = layer (1+k) i
      simpa only [Nat.add_comm 1 k] using layer_step ⟨k, by omega⟩ i
  exact (h 7 (by decide)).trans (funext basis_zero)

theorem shift_basis (j : Fin 8) : pull (pull (basis j)) = basis j + basis (nextJet j) := by
  rw [show pull (basis j) = half j from funext (first_half j)]
  exact funext (second_half j)

def jetPoly (j : Fin 8) (x : ℤ) : ℤ :=
  match j.val with
  | 0 => 32*x^6 + 96*x^5 + 80*x^4 + 16*x^3 + 38*x^2 + 59*x + 39
  | 1 => 192*x^5 + 960*x^4 + 1920*x^3 + 1968*x^2 + 1116*x + 321
  | 2 => 960*x^4 + 5760*x^3 + 13440*x^2 + 14496*x + 6156
  | 3 => 3840*x^3 + 23040*x^2 + 48000*x + 34656
  | 4 => 11520*x^2 + 57600*x + 74880
  | 5 => 23040*x + 69120
  | 6 => 23040
  | _ => 0

private theorem poly_step (j : Fin 8) (x : ℤ) :
    jetPoly j (x+1) = jetPoly j x + jetPoly (nextJet j) x := by
  fin_cases j <;> norm_num [jetPoly, nextJet] <;> ring

private theorem initial_coordinate : ∀ j : Fin 8, 3 * basis j 0 = jetPoly j 2 := by
  decide +kernel

theorem propagated (t : Nat) (j : Fin 8) :
    3 * walk (2*t) (basis j) 0 = jetPoly j ((t:ℤ)+2) := by
  induction t generalizing j with
  | zero => exact initial_coordinate j
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, walk_append]
    change 3 * walk (2*t) (pull (pull (basis j))) 0 = _
    rw [shift_basis, walk_add_vec]
    change 3 * (walk (2*t) (basis j) 0 + walk (2*t) (basis (nextJet j)) 0) = _
    rw [mul_add, ih j, ih (nextJet j), ← poly_step]
    congr 1

/-- Exact formula for accepted word counts of the explicit transfer matrix.
The source conjecture additionally requires the permutation-word bijection. -/
theorem graph_formula (n : Nat) (hn : 2 ≤ n) :
    3 * walk (2*n+3) accepting 0 =
      32*(n:ℤ)^6 + 96*(n:ℤ)^5 + 80*(n:ℤ)^4 + 16*(n:ℤ)^3 +
      38*(n:ℤ)^2 + 59*(n:ℤ) + 39 := by
  let t := n-2
  have hlen : 2*n+3 = 2*t+7 := by dsimp [t]; omega
  rw [hlen, walk_append, initial_walk, propagated]
  have hnum : (t:ℤ)+2 = n := by dsimp [t]; omega
  rw [hnum]
  rfl

end OeisA271648.Transfer

/- Source module Main. -/

namespace OeisA271648

/-- Shar's sextic for the cardinality of the actual host permutations. -/
theorem main : SourceConjecture := by
  intro n hn
  have h := Transfer.graph_formula n hn
  rw [← Closure.countWords_eq_walk, ← countHosts_eq_countWords] at h
  exact_mod_cast h

end OeisA271648

/-- Shar's original permutation-count conjecture. -/
theorem main : OeisA271648.SourceConjecture := OeisA271648.main
