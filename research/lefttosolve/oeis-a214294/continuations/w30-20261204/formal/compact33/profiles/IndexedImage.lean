import SymbolicImage

/-! Validate MDD image obligations by exact indexed child lookup. -/
namespace CapDP.IndexedImage
open CapDP.RowMachine CapDP.SymbolicImage

abbrev Context := Option (RowSpec × Nat)
structure Entry where
  ctx : Nat
  key : Key
  deriving DecidableEq
abbrev Hints := Nat → PairDigit → Digit → S → Nat

/-- Generate the group letter and next physical carry directly from the
at most five physical choices. Only the current carry and flush flag matter. -/
def alternatives (flush : Bool) (s : S) : List (Digit × S) :=
  ((shapes flush).filter (fun g => decide (
    ((s.val%8) &&& g.x)=0 ∧ ((s.val/8) &&& g.y)=0))).map fun g =>
      (⟨((s.val%8) ||| g.x)%8,Nat.mod_lt _ (by decide)⟩,edgeTarget s g)

theorem includes_nfa (flush : Bool) (s t : S) (g : Digit) (ht : t ∈ nfaStep (flush,g) s) :
    (g,t) ∈ alternatives flush s := by
  change t ∈ ((shapes flush).filter _ |>.map (edgeTarget s)).toFinset at ht
  obtain ⟨shape,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨hs,good⟩ := List.mem_filter.mp hm
  obtain ⟨lo,hi,letter⟩ := of_decide_eq_true good
  apply List.mem_map.mpr
  refine ⟨shape,List.mem_filter.mpr ⟨hs,decide_eq_true ⟨lo,hi⟩⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change ((s.val%8 ||| shape.x)%8) = g.val
    rw [letter,Nat.mod_eq_of_lt g.isLt]
  · rfl

def edgeOK (child : Children) (entries : Array Entry) (hints : Hints) (i nextCtx : Nat)
    (row : RowSpec) (k : Key) (d : PairDigit) (choice : Digit × S) : Bool :=
  if Allowed row d choice.1 then
    let src := child k.src d
    if src=0 then true else
      decide (entries[hints i d choice.1 choice.2]? =
        some ⟨nextCtx,⟨src,child k.dst (destDigit d choice.1),choice.2⟩⟩)
  else true

def entryOK (child : Children) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (i : Nat) : Bool :=
  match entries[i]? with
  | none => false
  | some e =>
    match contexts[e.ctx]? with
    | none => false
    | some none => decide (e.key.src≠1 ∨ e.key.state≠0 ∨ e.key.dst=1)
    | some (some (row,nextCtx)) =>
      if e.key.src=0 then true else
        (List.finRange 4).all fun d =>
          (alternatives row.flush e.key.state).all (edgeOK child entries hints i nextCtx row e.key d)

def checkBlock (child : Children) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (start count : Nat) : Bool :=
  (List.range count).all fun off => entryOK child contexts entries hints (start+off)

def allOK (child : Children) (contexts : Array Context) (entries : Array Entry) (hints : Hints) : Bool :=
  checkBlock child contexts entries hints 0 entries.size

theorem block_get (child : Children) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (start count off : Nat) (hoff : off < count)
    (pass : checkBlock child contexts entries hints start count=true) :
    entryOK child contexts entries hints (start+off)=true :=
  List.all_eq_true.mp pass off (List.mem_range.mpr hoff)

theorem all_get (child : Children) (contexts : Array Context) (entries : Array Entry)
    (hints : Hints) (i : Nat) (hi : i < entries.size)
    (pass : allOK child contexts entries hints=true) :
    entryOK child contexts entries hints i=true := by
  simpa only [Nat.zero_add] using block_get child contexts entries hints 0 entries.size i hi pass

inductive Spells (contexts : Array Context) : Nat → List RowSpec → Prop
  | nil {idx} (last : contexts[idx]?=some none) : Spells contexts idx []
  | cons {idx row nxt rest} (here : contexts[idx]?=some (some (row,nxt)))
      (more : Spells contexts nxt rest) : Spells contexts idx (row::rest)

theorem spells_nil {contexts : Array Context} {idx : Nat} (h : Spells contexts idx []) :
    contexts[idx]?=some none := by cases h with | nil finalCtx => exact finalCtx

theorem spells_cons {contexts : Array Context} {idx : Nat} {r : RowSpec} {rs : List RowSpec}
    (h : Spells contexts idx (r::rs)) :
    ∃ nextCtx, contexts[idx]?=some (some (r,nextCtx)) ∧ Spells contexts nextCtx rs := by
  cases h with
  | cons here rest => exact ⟨_,here,rest⟩

theorem get_bound {α : Type} (xs : Array α) (i : Nat) (x : α) (hit : xs[i]?=some x) :
    i < xs.size := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp hit
  exact inside

/-- The proof follows only the actual physical row of interest. The
checker establishes all permitted alternatives by direct indexed equality. -/
theorem indexed_path (child : Children) (dead : ∀ i, child 0 i=0)
    (contexts : Array Context) (entries : Array Entry) (hints : Hints)
    (pass : ∀ i < entries.size, entryOK child contexts entries hints i=true)
    {rows : List RowSpec} {q : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows q ins digits outs) {ctx i src dst : Nat}
    (spelling : Spells contexts ctx rows)
    (root : entries[i]? = some ⟨ctx,⟨src,dst,q⟩⟩)
    (readable : Reads child src ins) : Reads child dst outs := by
  induction trajectory generalizing ctx i src dst with
  | done =>
    have finalCtx := spells_nil spelling
    have checked := pass i (get_bound entries i _ root)
    simp only [entryOK,root,finalCtx,decide_eq_true_eq] at checked
    change src=1 at readable
    change dst=1
    rcases checked with h | h | h
    · exact (h readable).elim
    · exact (h rfl).elim
    · exact h
  | @step row rs q t d g is gs os allow move rest ih =>
    obtain ⟨nextCtx,here,spellingTail⟩ := spells_cons spelling
    by_cases bad : src=0
    · subst src
      exact (dead_rejects child dead _ readable).elim
    · have checked := pass i (get_bound entries i _ root)
      simp only [entryOK,root,here,if_neg bad] at checked
      have rowOK := List.all_eq_true.mp checked d (List.mem_finRange d)
      have choiceOK := List.all_eq_true.mp rowOK (g,t) (includes_nfa row.flush q t g move)
      by_cases empty : child src d=0
      · change Reads child (child src d) is at readable
        rw [empty] at readable
        exact (dead_rejects child dead _ readable).elim
      · have ref : entries[hints i d g t]? =
            some ⟨nextCtx,⟨child src d,child dst (destDigit d g),t⟩⟩ := by
          simpa only [edgeOK,if_pos allow,if_neg empty,decide_eq_true_eq] using choiceOK
        exact ih spellingTail ref readable

theorem indexed_inclusion (child : Children) (dead : ∀ i, child 0 i=0)
    (contexts : Array Context) (entries : Array Entry) (hints : Hints)
    (pass : allOK child contexts entries hints=true) (layout : List RowSpec)
    (ctx i src dst : Nat) (spelling : Spells contexts ctx layout)
    (root : entries[i]? = some ⟨ctx,⟨src,dst,0⟩⟩)
    (ins outs : List PairDigit) (gs : List Digit) (readable : Reads child src ins)
    (raster : Labels layout ins gs outs) (accepted : accept (word layout gs)=true) :
    Reads child dst outs := by
  have actual := (accept_iff_geometric_path _).mp accepted
  have walked := (walk_iff_physical ..).mpr ((physicalWalk_iff_evaluate ..).mpr actual)
  exact indexed_path child dead contexts entries hints (fun j hj => all_get _ _ _ _ j hj pass)
    ((image_characterization ..).mpr ⟨raster,walked⟩) spelling root readable

end CapDP.IndexedImage
