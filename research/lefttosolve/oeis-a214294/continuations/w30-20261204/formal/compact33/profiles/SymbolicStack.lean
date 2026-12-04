import RowMachine


/-! Universal inclusion of one symbolic column image in a certified four-way frontier. -/
namespace CapDP.SymbolicImage
open CapDP.RowMachine
abbrev PairDigit := Fin 4
abbrev Children := Nat → PairDigit → Nat

structure RowSpec where
  flush : Bool
  required : Option Bool

def merged (i : PairDigit) (g : Digit) : Bool := i.val.testBit 0 || g.val.testBit 0

def Allowed (row : RowSpec) (i : PairDigit) (g : Digit) : Prop :=
  ¬ (i.val.testBit 0 = true ∧ g.val.testBit 0 = true) ∧
  ¬ (i.val.testBit 1 = true ∧ g.val.testBit 1 = true) ∧
  (row.required = none ∨ row.required = some (merged i g))
instance (row : RowSpec) (i : PairDigit) (g : Digit) : Decidable (Allowed row i g) := by
  unfold Allowed
  infer_instance

def destDigit (i : PairDigit) (g : Digit) : PairDigit :=
  let y := i.val.testBit 1 || g.val.testBit 1
  let z := g.val.testBit 2
  have bounded (a b : Bool) : a.toNat + 2*b.toNat < 4 := by cases a <;> cases b <;> decide
  ⟨y.toNat + 2*z.toNat,bounded y z⟩

def Reads (child : Children) : Nat → List PairDigit → Prop
  | n, [] => n=1
  | n, i::is => Reads child (child n i) is

theorem dead_rejects (child : Children) (dead : ∀ i, child 0 i=0) (word : List PairDigit) :
    ¬ Reads child 0 word := by
  induction word with
  | nil => change 0 ≠ 1; decide
  | cons d ds ih => simpa only [Reads,dead] using ih

/-- The source two-bit rows, complete physical group symbols, and new
two-bit rows are synchronized. Free exterior rows can instead specify
their exact emitted bit to certify an interface mask. -/
inductive ImagePath : List RowSpec → S → List PairDigit → List Digit → List PairDigit → Prop
  | done : ImagePath [] 0 [] [] []
  | step {r : RowSpec} {rs : List RowSpec} {q q' : S} {d : PairDigit} {g : Digit}
      {ins : List PairDigit} {digits : List Digit} {outs : List PairDigit}
      (allow : Allowed r d g) (physical : q' ∈ nfaStep (r.flush,g) q)
      (rest : ImagePath rs q' ins digits outs) :
      ImagePath (r::rs) q (d::ins) (g::digits) (destDigit d g::outs)

def word (rows : List RowSpec) (gs : List Digit) : List RowInput :=
  List.zipWith (fun r g => (r.flush,g)) rows gs

def Labels : List RowSpec → List PairDigit → List Digit → List PairDigit → Prop
  | [], [], [], [] => True
  | r::rs, i::is, g::gs, o::os => Allowed r i g ∧ destDigit i g=o ∧ Labels rs is gs os
  | _, _, _, _ => False

theorem image_characterization (rows : List RowSpec) (q : S) (ins : List PairDigit)
    (gs : List Digit) (outs : List PairDigit) :
    ImagePath rows q ins gs outs ↔ Labels rows ins gs outs ∧ walk (word rows gs) q 0 := by
  constructor
  · intro hp
    induction hp with
    | done => exact ⟨True.intro,rfl⟩
    | step allow physical rest ih =>
      exact ⟨⟨allow,rfl,ih.1⟩,_,physical,ih.2⟩
  · induction rows generalizing q ins gs outs with
    | nil =>
      cases ins <;> cases gs <;> cases outs <;> simp [Labels,word,walk]
      intro eq
      subst q
      exact ImagePath.done
    | cons r rs ih =>
      cases ins with
      | nil => simp [Labels]
      | cons i is =>
        cases gs with
        | nil => simp [Labels]
        | cons g gs =>
          cases outs with
          | nil => simp [Labels]
          | cons o os =>
            rintro ⟨⟨allow,rfl,more⟩,q',move,tail⟩
            exact ImagePath.step allow move (ih _ _ _ _ ⟨more,tail⟩)

structure Key where
  src : Nat
  dst : Nat
  state : S
  deriving DecidableEq

abbrev Bank := Nat → Finset Key

/-- Each included physical row choice either enters an empty source node
or points to a certified obligation with one fewer row to read. -/
def Local (child : Children) (bank : Bank) : List RowSpec → Key → Prop
  | [], k => k.src ≠ 1 ∨ k.state ≠ 0 ∨ k.dst = 1
  | r::rs, k => k.src = 0 ∨ ∀ (i : PairDigit) (g : Digit),
      Allowed r i g → ∀ q' ∈ nfaStep (r.flush,g) k.state,
        child k.src i = 0 ∨ ⟨child k.src i,child k.dst (destDigit i g),q'⟩ ∈ bank rs.length

def Checked (child : Children) (bank : Bank) : List RowSpec → Prop
  | [] => ∀ k ∈ bank 0, Local child bank [] k
  | r::rs => (∀ k ∈ bank (rs.length+1), Local child bank (r::rs) k) ∧ Checked child bank rs

theorem universal_inclusion (child : Children) (dead : ∀ i, child 0 i=0) (bank : Bank)
    {rows : List RowSpec} {q : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows q ins digits outs) (checked : Checked child bank rows)
    {src dst : Nat} (present : (⟨src,dst,q⟩ : Key) ∈ bank rows.length)
    (readable : Reads child src ins) : Reads child dst outs := by
  induction trajectory generalizing src dst with
  | done =>
    have localCheck := checked _ present
    change src=1 at readable
    change dst=1
    rcases localCheck with contra | contra | ok
    · exact (contra readable).elim
    · exact (contra rfl).elim
    · exact ok
  | @step row rs q q' i g is ds os allow physical rest ih =>
    have localCheck := checked.1 _ present
    rcases localCheck with empty | all
    · change src=0 at empty
      subst src
      exact (dead_rejects child dead (i::is) readable).elim
    · rcases all i g allow q' physical with empty | nextKey
      · change Reads child (child src i) is at readable
        rw [empty] at readable
        exact (dead_rejects child dead is readable).elim
      · exact ih checked.2 nextKey readable

theorem accepted_group_image (child : Children) (dead : ∀ i, child 0 i=0) (bank : Bank)
    (rows : List RowSpec) (src dst : Nat) (ins outs : List PairDigit) (digits : List Digit)
    (checked : Checked child bank rows) (present : (⟨src,dst,0⟩ : Key) ∈ bank rows.length)
    (readable : Reads child src ins) (labels : Labels rows ins digits outs)
    (accepted : accept (word rows digits)=true) : Reads child dst outs := by
  have high := (accept_iff_geometric_path _).mp accepted
  have geom := (physicalWalk_iff_evaluate ..).mpr high
  have path := (walk_iff_physical ..).mpr geom
  exact universal_inclusion child dead bank ((image_characterization ..).mpr ⟨labels,path⟩)
    checked present readable

end CapDP.SymbolicImage

#check CapDP.SymbolicImage.accepted_group_image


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

#check CapDP.IndexedImage.indexed_inclusion


namespace CapDP.DirectImage

open CapDP.RowMachine CapDP.SymbolicImage CapDP.IndexedImage

def check (child : Children) : List RowSpec → Nat → Nat → S → Bool
  | [], a, b, s => decide (a ≠ 1 ∨ s ≠ 0 ∨ b = 1)
  | row::rs, a, b, s =>
    if a = 0 then true else
      (List.finRange 4).all fun i =>
        if child a i = 0 then true else
          (alternatives row.flush s).all fun choice =>
            if Allowed row i choice.1 then
              check child rs (child a i) (child b (destDigit i choice.1)) choice.2
            else true

theorem sound (child : Children) (dead : ∀ i, child 0 i = 0)
    {rows : List RowSpec} {s : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath rows s ins digits outs) {src dst : Nat}
    (cert : check child rows src dst s = true) (reads : Reads child src ins) :
    Reads child dst outs := by
  induction trajectory generalizing src dst with
  | done =>
    change src = 1 at reads
    change dst = 1
    have h : src ≠ 1 ∨ (0 : S) ≠ 0 ∨ dst = 1 := of_decide_eq_true cert
    rcases h with h | h | h
    · exact (h reads).elim
    · exact (h rfl).elim
    · exact h
  | @step row rs s t i g is gs os allow physical rest ih =>
    by_cases empty : src = 0
    · subst src
      exact (dead_rejects child dead _ reads).elim
    change Reads child (child src i) is at reads
    by_cases absent : child src i = 0
    · rw [absent] at reads
      exact (dead_rejects child dead _ reads).elim
    simp only [check, if_neg empty] at cert
    have byDigit := List.all_eq_true.mp cert i (List.mem_finRange i)
    simp only [if_neg absent] at byDigit
    have pieceCheck := List.all_eq_true.mp byDigit (g,t) (includes_nfa row.flush s t g physical)
    simp only [if_pos allow] at pieceCheck
    exact ih pieceCheck reads

theorem accepted (child : Children) (dead : ∀ i, child 0 i = 0)
    (rows : List RowSpec) (src dst : Nat) (ins outs : List PairDigit) (digits : List Digit)
    (cert : check child rows src dst 0 = true) (readable : Reads child src ins)
    (labels : Labels rows ins digits outs) (acceptedWord : accept (word rows digits) = true) :
    Reads child dst outs := by
  have high := (accept_iff_geometric_path _).mp acceptedWord
  have geom := (physicalWalk_iff_evaluate ..).mpr high
  have path := (walk_iff_physical ..).mpr geom
  exact sound child dead ((image_characterization ..).mpr ⟨labels,path⟩) cert readable

end CapDP.DirectImage

#check CapDP.DirectImage.accepted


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

#check CapDP.WeightedImage.indexed_path

