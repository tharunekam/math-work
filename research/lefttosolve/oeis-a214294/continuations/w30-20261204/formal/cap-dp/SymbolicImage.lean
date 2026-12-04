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
