import Scanner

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
