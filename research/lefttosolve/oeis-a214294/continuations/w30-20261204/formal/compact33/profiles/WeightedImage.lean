import IndexedImage

/-! Certified one-column image families indexed by the exact number of newly uncovered cells. -/
namespace CapDP.WeightedImage
open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage

/-- Upper half-columns have one measured row per ordinary row transition.
Both open overhang rows are flushed and retain their collision obligations. -/
def charge (row : RowSpec) (d : PairDigit) (g : Digit) : Nat :=
  ((!row.flush) && !(merged d g)).toNat

def cost : List RowSpec → List PairDigit → List Digit → Nat
  | row::rs, d::ds, g::gs => charge row d g + cost rs ds gs
  | _, _, _ => 0

structure Work where
  ctx : Nat
  rem : Nat
  key : Key
  deriving DecidableEq

def terminal (k : Key) (remaining : Nat) : Bool :=
  decide (k.src ≠ 1 ∨ k.state ≠ 0 ∨ remaining ≠ 0 ∨ k.dst = 1)

/-- Check every incoming digit and every compatible physical one-anchor choice.
Only accepted source words with the exact remaining charge must be included. -/
def everyChoice (child : Children) (row : RowSpec) (k : Key) (remaining : Nat)
    (verify : PairDigit → Digit → S → Key → Nat → Bool) : Bool :=
  if k.src=0 then true else
    (List.finRange 4).all fun d =>
      (alternatives row.flush k.state).all fun p =>
        if Allowed row d p.1 then
          let src := child k.src d
          let delta := charge row d p.1
          if src=0 ∨ remaining<delta then true else
            verify d p.1 p.2 ⟨src,child k.dst (destDigit d p.1),p.2⟩ (remaining-delta)
        else true

private theorem productive_choice (child : Children) (row : RowSpec) (k : Key) (remaining : Nat)
    (verify : PairDigit → Digit → S → Key → Nat → Bool)
    (good : everyChoice child row k remaining verify=true)
    (src : k.src≠0) (d : PairDigit) (g : Digit) (t : S)
    (allow : Allowed row d g) (move : t∈nfaStep (row.flush,g) k.state)
    (next : child k.src d≠0) (enough : charge row d g ≤ remaining) :
    verify d g t ⟨child k.src d,child k.dst (destDigit d g),t⟩ (remaining-charge row d g)=true := by
  simp only [everyChoice,if_neg src] at good
  have digitOK := List.all_eq_true.mp good d (List.mem_finRange d)
  have choiceOK := List.all_eq_true.mp digitOK (g,t) (includes_nfa row.flush k.state t g move)
  have keep : ¬ (child k.src d=0 ∨ remaining<charge row d g) := by
    rintro (h|h)
    · exact next h
    · omega
  simpa only [if_pos allow,if_neg keep] using choiceOK

private theorem terminal_reads (src dst rem : Nat) (checked : terminal ⟨src,dst,0⟩ rem=true)
    (exactCost : rem=0) (readable : src=1) : dst=1 := by
  change decide (src≠1 ∨ (0 : S)≠0 ∨ rem≠0 ∨ dst=1)=true at checked
  rcases of_decide_eq_true checked with h | h | h | h
  · exact (h readable).elim
  · exact (h rfl).elim
  · exact (h exactCost).elim
  · exact h

/-- Reference evaluator for small certificate controls. -/
def direct (child : Children) : List RowSpec → Key → Nat → Bool
  | [], k, rem => terminal k rem
  | r::rs, k, rem => everyChoice child r k rem (fun _ _ _ k' n => direct child rs k' n)

theorem direct_path (child : Children) (dead : ∀ i, child 0 i=0)
    {rows : List RowSpec} {q : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows q ins digits outs) {src dst rem : Nat}
    (checked : direct child rows ⟨src,dst,q⟩ rem=true)
    (exactCost : rem=cost rows ins digits) (readable : Reads child src ins) :
    Reads child dst outs := by
  induction trajectory generalizing src dst rem with
  | done => exact terminal_reads src dst rem checked exactCost readable
  | @step row rs q t d g is gs os allow move rest ih =>
    by_cases bad : src=0
    · subst src
      exact (dead_rejects child dead _ readable).elim
    by_cases empty : child src d=0
    · change Reads child (child src d) is at readable
      rw [empty] at readable
      exact (dead_rejects child dead _ readable).elim
    change rem=charge row d g + cost rs is gs at exactCost
    have next := productive_choice child row ⟨src,dst,q⟩ rem
      (fun _ _ _ k' n => direct child rs k' n) checked bad d g t allow move empty (by omega)
    exact ih next (by omega) readable

def checkedAt (child : Children) (contexts : Array Context) (work : Array Work)
    (hints : Hints) (idx : Nat) : Bool :=
  match work[idx]? with
  | none => false
  | some w =>
    match contexts[w.ctx]? with
    | none => false
    | some none => terminal w.key w.rem
    | some (some (row,nextCtx)) => everyChoice child row w.key w.rem fun d g t k rem =>
        decide (work[hints idx d g t]? = some ⟨nextCtx,rem,k⟩)

def block (child : Children) (contexts : Array Context) (work : Array Work)
    (hints : Hints) (start count : Nat) : Bool :=
  (List.range count).all fun i => checkedAt child contexts work hints (start+i)

theorem block_get (child : Children) (contexts : Array Context) (work : Array Work) (hints : Hints)
    (start count i : Nat) (inside : i<count) (ok : block child contexts work hints start count=true) :
    checkedAt child contexts work hints (start+i)=true :=
  List.all_eq_true.mp ok i (List.mem_range.mpr inside)

theorem indexed_path (child : Children) (dead : ∀ i, child 0 i=0)
    (contexts : Array Context) (work : Array Work) (hints : Hints)
    (pass : ∀ i<work.size, checkedAt child contexts work hints i=true)
    {rows : List RowSpec} {q : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows q ins digits outs) {ctx idx src dst rem : Nat}
    (spelling : Spells contexts ctx rows)
    (root : work[idx]?=some ⟨ctx,rem,⟨src,dst,q⟩⟩)
    (exactCost : rem=cost rows ins digits) (readable : Reads child src ins) :
    Reads child dst outs := by
  induction trajectory generalizing ctx idx src dst rem with
  | done =>
    have checked := pass idx (get_bound work idx _ root)
    simp only [checkedAt,root,spells_nil spelling] at checked
    exact terminal_reads src dst rem checked exactCost readable
  | @step row rs q t d g is gs os allow move rest ih =>
    obtain ⟨nextCtx,here,spellingTail⟩ := spells_cons spelling
    by_cases bad : src=0
    · subst src
      exact (dead_rejects child dead _ readable).elim
    by_cases empty : child src d=0
    · change Reads child (child src d) is at readable
      rw [empty] at readable
      exact (dead_rejects child dead _ readable).elim
    have checked := pass idx (get_bound work idx _ root)
    simp only [checkedAt,root,here] at checked
    change rem=charge row d g + cost rs is gs at exactCost
    have next := productive_choice child row ⟨src,dst,q⟩ rem
      (fun d g t k n => decide (work[hints idx d g t]?=some ⟨nextCtx,n,k⟩))
      checked bad d g t allow move empty (by omega)
    exact ih spellingTail (of_decide_eq_true next) (by omega) readable

end CapDP.WeightedImage
