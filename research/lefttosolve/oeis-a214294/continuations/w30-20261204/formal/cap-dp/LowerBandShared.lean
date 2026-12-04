import LowerBand

/-! A layered work list for the lower-band checker. A certified stronger
subproblem can discharge every row history started at a weaker one. -/
namespace CapDP.LowerBand
namespace Shared

structure Dominates (p q : State) : Prop where
  source : p.source=q.source
  target : p.target=q.target
  low : p.low=q.low
  high : p.high=q.high
  paid : p.paid≤q.paid
  debt : p.target=0 ∨ q.claimed+p.paid≤p.claimed+q.paid

instance (p q : State) : Decidable (Dominates p q) :=
  decidable_of_iff (p.source=q.source ∧ p.target=q.target ∧ p.low=q.low ∧ p.high=q.high ∧
    p.paid≤q.paid ∧ (p.target=0 ∨ q.claimed+p.paid≤p.claimed+q.paid)) ⟨
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
      fun h => ⟨h.source,h.target,h.low,h.high,h.paid,h.debt⟩⟩

theorem reflexive (q : State) : Dominates q q :=
  ⟨rfl,rfl,rfl,rfl,le_rfl,Or.inr le_rfl⟩

theorem transitive {p q z : State} (a : Dominates p q) (b : Dominates q z) : Dominates p z := by
  refine ⟨a.source.trans b.source,a.target.trans b.target,a.low.trans b.low,a.high.trans b.high,
    a.paid.trans b.paid,?_⟩
  rcases a.debt with dead | first
  · exact Or.inl dead
  rcases b.debt with dead | second
  · exact Or.inl (a.target.trans dead)
  · exact Or.inr (by omega)

theorem after_move {p q : State} (t : Table) (a : Mark) (dom : Dominates p q) :
    Dominates (move t p a) (move t q a) := by
  have src := dom.source
  have dst := dom.target
  refine ⟨by simp only [move,src],by simp only [move,dst],rfl,rfl,?_,?_⟩
  · simp only [move,src]
    have paid := dom.paid
    omega
  · rcases dom.debt with dead | balance
    · exact Or.inl (by simp [move,edge,dead])
    · right
      simp only [move,src,dst]
      omega

theorem rerun {t w ss q f} (path : RowsRun t w ss q f) {p : State} (dom : Dominates p q) :
    ∃ z, RowsRun t w ss p z ∧ Dominates z f := by
  induction path generalizing p with
  | stop => exact ⟨p,RowsRun.stop _,dom⟩
  | @step s ss q f a phys tail ih =>
    have strong : Physical w p.low p.high s a := by rw [dom.low,dom.high]; exact phys
    obtain ⟨z,run,close⟩ := ih (after_move t a dom)
    exact ⟨z,RowsRun.step strong run,close⟩

def Safe (t : Table) (w cap : Nat) (ss : List Stage) (q : State) : Prop :=
  ∀ f, RowsRun t w ss q f → f.source=1 → f.paid≤cap → f.low=0 → f.high=0 →
    f.target=1 ∧ f.claimed≤f.paid

theorem weaker_safe {t w cap ss p q} (dom : Dominates p q)
    (safe : Safe t w cap ss p) : Safe t w cap ss q := by
  intro f run accept cheap bottom flush
  obtain ⟨z,path,h⟩ := rerun run dom
  obtain ⟨good,under⟩ := safe z path (h.source.trans accept) (h.paid.trans cheap)
    (h.low.trans bottom) (h.high.trans flush)
  have debt := h.debt
  have accepted := h.target.symm.trans good
  exact ⟨accepted,by omega⟩

def Covers (xs ys : List State) : Prop :=
  ∀ q ∈ ys, ∃ p ∈ xs, Dominates p q

def insert (q : State) : List State → List State
  | [] => [q]
  | p::ps => if Dominates p q then p::ps else if Dominates q p then q::ps else q::p::ps

theorem insert_covers (q : State) (xs : List State) : Covers (insert q xs) (q::xs) := by
  cases xs with
  | nil =>
    intro p hp
    exact ⟨p,hp,reflexive _⟩
  | cons p ps =>
    by_cases a : Dominates p q
    · simp only [insert,if_pos a]
      intro z hz
      rcases List.mem_cons.mp hz with equal | tail
      · subst z
        exact ⟨p,List.mem_cons_self,a⟩
      · exact ⟨z,tail,reflexive _⟩
    · by_cases b : Dominates q p
      · simp only [insert,if_neg a,if_pos b]
        intro z hz
        rcases List.mem_cons.mp hz with equal | tail
        · subst z
          exact ⟨q,List.mem_cons_self,reflexive _⟩
        rcases List.mem_cons.mp tail with equal | tail
        · subst z
          exact ⟨q,List.mem_cons_self,b⟩
        · exact ⟨z,List.mem_cons_of_mem _ tail,reflexive _⟩
      · simp only [insert,if_neg a,if_neg b]
        exact fun z h => ⟨z,h,reflexive _⟩

def merge : List State → List State
  | [] => []
  | q::qs => insert q (merge qs)

theorem merge_covers (xs : List State) : Covers (merge xs) xs := by
  induction xs with
  | nil => exact fun _ h => False.elim (by simp at h)
  | cons q qs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with equal | tail
    · subst z
      exact insert_covers q (merge qs) _ List.mem_cons_self
    · obtain ⟨p,hp,dom⟩ := ih _ tail
      obtain ⟨a,ha,strong⟩ := insert_covers q (merge qs) p (List.mem_cons_of_mem _ hp)
      exact ⟨a,ha,transitive strong dom⟩

/-- The numeric comparison only orders candidate neighbours. Every elimination
independently tests the full dominance predicate, so no range assumption is needed. -/
def key (q : State) : Nat :=
  (((q.source*4294967296+q.target)*1024+q.low)*1024+q.high)*1024+q.paid*32+(31-q.claimed)

def radix : Nat → List State → List State
  | 0, xs => xs
  | k+1, a::b::rest =>
    let xs := a::b::rest
    radix k (xs.filter (fun t => !(key t).testBit k)) ++
      radix k (xs.filter (fun t => (key t).testBit k))
  | _+1, xs => xs

theorem radix_mem (n : Nat) (t : State) (xs : List State) : t∈radix n xs ↔ t∈xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b rest =>
        change t∈(radix n _ ++ radix n _) ↔ _
        rw [List.mem_append,ih,ih,List.mem_filter,List.mem_filter]
        cases flag : (key t).testBit n <;> simp

def reduce (xs : List State) : List State := merge (radix 96 xs)

theorem reduce_covers (xs : List State) : Covers (reduce xs) xs := by
  intro q h
  exact merge_covers _ q ((radix_mem ..).mpr h)

def successors (t : Table) (w cap : Nat) (s : Stage) (xs : List State) : List State :=
  xs.flatMap fun q => if q.source=0 ∨ cap<q.paid then []
    else ((choices w q.low q.high s).map (move t q)).filter fun v => decide (v.source≠0 ∧ v.paid≤cap)

def check (t : Table) (w cap : Nat) : List Stage → List State → Bool
  | [], xs => xs.all (checked t w cap [])
  | s::ss, xs => check t w cap ss (reduce (successors t w cap s xs))

theorem sound {t w cap ss xs} (pass : check t w cap ss xs=true) :
    ∀ q∈xs, Safe t w cap ss q := by
  induction ss generalizing xs with
  | nil =>
    intro q h f run live budget low high
    exact checked_sound ((List.all_eq_true.mp pass) q h) run live budget low high
  | cons s ss ih =>
    intro q h f run accept budget bottom flush
    have live := start_live run (show f.source≠0 by omega)
    have cheap := (paid_mono run).trans budget
    have guard' : ¬ (q.source=0 ∨ cap<q.paid) := by omega
    cases run with
    | @step _ _ _ _ a phys tail =>
      have yes : move t q a∈successors t w cap s xs := by
        apply List.mem_flatMap.mpr
        refine ⟨q,h,?_⟩
        rw [if_neg guard']
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,(choice_iff ..).mpr phys,rfl⟩,?_⟩
        exact decide_eq_true ⟨start_live tail (by omega),(paid_mono tail).trans budget⟩
      obtain ⟨p,hp,dom⟩ := reduce_covers _ _ yes
      have safe := ih pass p hp
      exact weaker_safe dom safe f tail accept budget bottom flush

end Shared
end CapDP.LowerBand
