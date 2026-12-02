module

public import A350417ToGrid

@[expose] public section
namespace A350417.Event

structure Batch where
  time : Nat
  sides : Finset Nat
  deriving DecidableEq

def addRelease (cal : Nat → Nat) (t : Nat) (S : Finset Nat) (j : Nat) : Nat :=
  cal j + ∑ s ∈ S, if t + s = j then s else 0

inductive EventRun (H : Nat) : Nat → Nat → Finset Nat → (Nat → Nat) → List Batch → Prop
  | terminal {t F A cal S} : t < H → S.Nonempty → S ⊆ A → (∑ s ∈ S, s) = F →
      (∀ j, t < j → j < H → addRelease cal t S j = 0) →
      EventRun H t F A cal [⟨t, S⟩]
  | step {t F A cal S u rest} : t < H → S.Nonempty → S ⊆ A → (∑ s ∈ S, s) = F →
      t < u → u < H → 0 < addRelease cal t S u →
      (∀ j, t < j → j < u → addRelease cal t S j = 0) →
      EventRun H u (addRelease cal t S u) (A \ S) (addRelease cal t S) rest →
      EventRun H t F A cal (⟨t, S⟩ :: rest)

def Realizes (tiles : List Tile) (trace : List Batch) : Prop :=
  ∀ t s, (∃ b ∈ trace, b.time = t ∧ s ∈ b.sides) ↔
    (∃ p ∈ tiles, p.y = t ∧ p.s = s)

private def startSides (tiles : List Tile) (t : Nat) : Finset Nat :=
  match tiles with
  | [] => ∅
  | p :: ps => if p.y = t then insert p.s (startSides ps t) else startSides ps t

private theorem mem_startSides {tiles : List Tile} {t s : Nat} :
    s ∈ startSides tiles t ↔ ∃ p ∈ tiles, p.y = t ∧ p.s = s := by
  induction tiles with
  | nil => simp [startSides]
  | cons p ps ih =>
    by_cases hy : p.y = t
    · simp [startSides, hy, ih, eq_comm]
    · have hn := Ne.symm hy
      simp [startSides,hy,hn,ih,eq_comm]

private theorem sum_startSides (tiles : List Tile) (unique : (tiles.map Tile.s).Nodup)
    (t : Nat) (f : Nat → Nat) : (∑ s ∈ startSides tiles t, f s) =
      (tiles.map fun p => if p.y = t then f p.s else 0).sum := by
  induction tiles with
  | nil => simp [startSides]
  | cons p ps ih =>
    have hu := List.nodup_cons.mp unique
    have fresh : p.s ∉ startSides ps t := by
      intro hm
      obtain ⟨q,hq,_,he⟩ := mem_startSides.mp hm
      exact hu.1 (List.mem_map.mpr ⟨q,hq,he⟩)
    by_cases hy : p.y = t <;> simp [startSides, hy, fresh, ih hu.2]

private def past (tiles : List Tile) (t j : Nat) : Nat :=
  (tiles.map fun p => if p.y < t ∧ p.y + p.s = j then p.s else 0).sum

private theorem past_zero (tiles : List Tile) (j : Nat) : past tiles 0 j = 0 := by
  induction tiles with
  | nil => rfl
  | cons p ps ih => simp [past]

private theorem past_step (tiles : List Tile) (t j : Nat) :
    past tiles t j + (tiles.map fun p => if p.y = t then
      (if t + p.s = j then p.s else 0) else 0).sum = past tiles (t+1) j := by
  induction tiles with
  | nil => rfl
  | cons p ps ih =>
    have one : (if p.y < t ∧ p.y+p.s=j then p.s else 0) +
        (if p.y=t then (if t+p.s=j then p.s else 0) else 0) =
        (if p.y<t+1 ∧ p.y+p.s=j then p.s else 0) := by split_ifs <;> omega
    simp only [past, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem calendar_step {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {t : Nat} {cal : Nat → Nat} (hc : ∀ j, cal j = past tiles t j) (j : Nat) :
    addRelease cal t (startSides tiles t) j = past tiles (t+1) j := by
  rw [addRelease, hc, sum_startSides tiles G.sizes t (fun s => if t+s=j then s else 0)]
  exact past_step tiles t j

private theorem gap_past {tiles : List Tile} {a b : Nat}
    (gap : ∀ p ∈ tiles, a ≤ p.y → p.y < b → False) (hle : a ≤ b) (j : Nat) :
    past tiles a j = past tiles b j := by
  unfold past
  congr 1
  apply List.map_congr_left
  intro p hp
  have eq : p.y < a ↔ p.y < b := by
    constructor
    · exact fun h => lt_of_lt_of_le h hle
    · intro h
      by_contra neg
      exact gap p hp (by omega) h
  simp only [eq]

private theorem ending_past {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    (j : Nat) : past tiles j j = endsWidth tiles j := by
  unfold past endsWidth
  congr 1
  apply List.map_congr_left
  intro p hp
  have positive := (G.bounds p hp).1
  split_ifs <;> omega

private theorem no_starts {tiles : List Tile} {j : Nat} (none : ∀ p ∈ tiles, p.y ≠ j) :
    startsWidth tiles j = 0 := by
  induction tiles with
  | nil => rfl
  | cons p ps ih =>
    have hy := none p (by simp)
    have ht := ih fun q hq => none q (List.mem_cons_of_mem _ hq)
    simpa [startsWidth, hy] using ht

private theorem start_positive {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {p : Tile} (hp : p ∈ tiles) : 0 < startsWidth tiles p.y := by
  have lower : ∀ l : List Tile, p ∈ l → p.s ≤ startsWidth l p.y := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | mem
      · simp [startsWidth]
      · have tail := ih mem
        simp only [startsWidth, List.map_cons, List.sum_cons] at tail ⊢
        omega
  exact lt_of_lt_of_le (G.bounds p hp).1 (lower tiles hp)

private def RealizesFrom (tiles : List Tile) (t : Nat) (trace : List Batch) : Prop :=
  ∀ v s, (∃ b ∈ trace, b.time = v ∧ s ∈ b.sides) ↔
    t ≤ v ∧ ∃ p ∈ tiles, p.y = v ∧ p.s = s

private theorem realizes_cons {tiles : List Tile} {t u : Nat} {rest : List Batch}
    (advance : t < u) (gap : ∀ p ∈ tiles, t < p.y → p.y < u → False)
    (tail : RealizesFrom tiles u rest) :
    RealizesFrom tiles t (⟨t,startSides tiles t⟩ :: rest) := by
  intro v s
  constructor
  · rintro ⟨b,hb,hv,hs⟩
    rcases List.mem_cons.mp hb with rfl | hm
    · change t = v at hv
      subst v
      exact ⟨le_rfl,mem_startSides.mp hs⟩
    · obtain ⟨hu,found⟩ := (tail v s).mp ⟨b,hm,hv,hs⟩
      exact ⟨by omega,found⟩
  · rintro ⟨ht,found⟩
    by_cases eq : t = v
    · subst v
      exact ⟨_,List.mem_cons_self, rfl, mem_startSides.mpr found⟩
    · obtain ⟨p,hp,hy,hs⟩ := found
      have hu : u ≤ v := by
        by_contra neg
        exact gap p hp (by omega) (by omega)
      obtain ⟨b,hb,hv,hm⟩ := (tail v s).mpr ⟨hu,p,hp,hy,hs⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,hv,hm⟩

private theorem build_run {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    (t F : Nat) (A : Finset Nat) (cal : Nat → Nat) (ht : t < H) (hf : 0 < F)
    (width : F = startsWidth tiles t)
    (stock : ∀ p ∈ tiles, t ≤ p.y → p.s ∈ A)
    (calendar : ∀ j, cal j = past tiles t j) :
    ∃ trace, EventRun H t F A cal trace ∧ RealizesFrom tiles t trace := by
  classical
  let S := startSides tiles t
  have full : (∑ s ∈ S, s) = F := (sum_startSides tiles G.sizes t id).trans width.symm
  have someSide : S.Nonempty := by
    by_contra! empty
    rw [empty] at full
    simp at full
    omega
  have subset : S ⊆ A := by
    intro s hs
    obtain ⟨p,hp,hy,rfl⟩ := mem_startSides.mp hs
    exact stock p hp (by omega)
  let nextAvail := A \ S
  let nextCal := addRelease cal t S
  have stepCal (j : Nat) : nextCal j = past tiles (t+1) j := calendar_step G calendar j
  by_cases later : ∃ u, t < u ∧ ∃ p ∈ tiles, p.y = u
  · let u := Nat.find later
    obtain ⟨tu,p,hp,py⟩ := Nat.find_spec later
    have time : p.y = u := py
    have tu' : t < u := tu
    have uH : u < H := time ▸ (G.bounds p hp).2.2.2
    have gap (q : Tile) (hq : q ∈ tiles) (tq : t < q.y) (qu : q.y < u) : False :=
      Nat.find_min later qu ⟨tq,q,hq,rfl⟩
    have nextCalEq (j : Nat) : nextCal j = past tiles u j :=
      (stepCal j).trans (gap_past (fun q hq h1 h2 => gap q hq (by omega) h2) (by omega) j)
    have freeEq : nextCal u = startsWidth tiles u :=
      (nextCalEq u).trans ((ending_past G u).trans (G.event_balance (by omega) uH).symm)
    have pos : 0 < nextCal u := freeEq ▸ time ▸ start_positive G hp
    have zero (j : Nat) (tj : t < j) (ju : j < u) : nextCal j = 0 := by
      have go : past tiles (t+1) j = past tiles j j :=
        gap_past (fun q hq h1 h2 => gap q hq (by omega) (by omega)) (by omega) j
      rw [stepCal,go,ending_past G,(G.event_balance (by omega) (by omega : j < H)).symm]
      exact no_starts fun q hq eq => gap q hq (by omega) (by omega)
    have future (q : Tile) (hq : q ∈ tiles) (huq : u ≤ q.y) : q.s ∈ nextAvail := by
      apply Finset.mem_sdiff.mpr
      refine ⟨stock q hq (by omega),?_⟩
      intro prev
      obtain ⟨p',hp',hy,hs⟩ := mem_startSides.mp prev
      have eq := List.inj_on_of_nodup_map G.sizes hp' hq hs
      subst p'
      omega
    obtain ⟨rest,valid,real⟩ := build_run G u (nextCal u) nextAvail nextCal uH pos freeEq future nextCalEq
    exact ⟨_,EventRun.step ht someSide subset full tu' uH pos zero valid,realizes_cons tu' gap real⟩
  · have gap (q : Tile) (hq : q ∈ tiles) (tq : t < q.y) (_ : q.y < H) : False :=
      later ⟨q.y,tq,q,hq,rfl⟩
    have zero (j : Nat) (tj : t < j) (jh : j < H) : nextCal j = 0 := by
      have go : past tiles (t+1) j = past tiles j j :=
        gap_past (fun q hq h1 h2 => gap q hq (by omega) (by omega)) (by omega) j
      rw [stepCal,go,ending_past G,(G.event_balance (by omega) jh).symm]
      exact no_starts fun q hq eq => gap q hq (by omega) (by omega)
    have empty : RealizesFrom tiles H [] := by
      intro v s
      simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      rintro hv ⟨q,hq,hy,_⟩
      have := (G.bounds q hq).2.2.2
      omega
    exact ⟨_,EventRun.terminal ht someSide subset full zero,realizes_cons ht gap empty⟩
termination_by H-t
decreasing_by omega

theorem GridPacking.exists_eventRun {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    (hn : 0 < n) (hH : 0 < H) :
    ∃ trace, EventRun H 0 n ((Finset.range n).erase 0) (fun _ => 0) trace ∧ Realizes tiles trace := by
  have av (p : Tile) (hp : p ∈ tiles) (_ : 0 ≤ p.y) : p.s ∈ (Finset.range n).erase 0 :=
    Finset.mem_erase.mpr ⟨Nat.ne_of_gt (G.bounds p hp).1,Finset.mem_range.mpr (G.bounds p hp).2.1⟩
  obtain ⟨trace,valid,real⟩ := build_run G 0 n _ (fun _ => 0) hH hn (G.starts_zero hH).symm av
    (fun j => (past_zero tiles j).symm)
  exact ⟨trace,valid,fun v s => by simpa using real v s⟩

#print axioms GridPacking.exists_eventRun
end A350417.Event
