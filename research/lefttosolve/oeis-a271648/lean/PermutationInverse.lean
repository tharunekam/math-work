import PermutationCoding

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
      refine ⟨some (ir,ic),pairFrame s i.val _ _ rr cc,?_,?_⟩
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
