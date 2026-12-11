import PureNumericDefault

/-! Consume the inherited packed instruction bits directly, while retaining the
original state action and a separate remaining search depth for every item. -/
namespace E1052H3Ced9.PackedWorklist
open WitegForest WitegDirective WitegStrictPools WitegDyadicDirective
open WitegRawTerminals WitegRejectedDispatch

abbrev Item := Nat × Option State

def digit (word : Nat) : Nat :=
  if word.testBit 0 then 8 else if word.testBit 1 then 1 else 0

def tail (word : Nat) : Nat :=
  word >>> (if word.testBit 0 then 1 else 2)

def scan (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) :
    Nat → List Item → Nat → Bool
  | 0, _, _ => false
  | _+1, [], word => word == 0
  | _+1, (_,none) :: _, _ => false
  | _+1, (0,some _) :: _, _ => false
  | fuel+1, (depth+1,some s) :: rest, word =>
    forceState s fun state => forceNat (tail word) fun next =>
      match WitegPricesRun.action P price c state (digit word) with
      | .failed => false
      | .done => scan P price c fuel rest next
      | .next xs => scan P price c fuel (xs.map (fun x => (depth,x)) ++ rest) next

def Closed (c : Config) (item : Item) : Prop :=
  match item with
  | (_,none) => False
  | (depth,some s) => (visit c depth s).unresolved = 0

private theorem closed_children (c : Config) (depth : Nat) (xs : List (Option State))
    (h : ∀ x ∈ xs, Closed c (depth,x)) :
    (WitegTreeTraversal.childrenCount (visit c depth) xs).unresolved = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have rest := ih (fun t ht => h t (List.mem_cons_of_mem x ht))
    cases x with
    | none => exact False.elim hx
    | some s =>
      change (visit c depth s).unresolved +
        (WitegTreeTraversal.childrenCount (visit c depth) xs).unresolved = 0
      rw [show (visit c depth s).unresolved = 0 from hx, rest]

theorem scan_sound (P : Nat → Nat → Bool)
    (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (c : Config) (price : Nat → Fraction) (up : WitegDyadicFast.Upper c price)
    (positive : 0 < c.tailCap.den) (fuel : Nat) (pending : List Item) (word : Nat)
    (h : scan P price c fuel pending word = true) :
    ∀ item ∈ pending, Closed c item := by
  induction fuel generalizing pending word with
  | zero => contradiction
  | succ fuel ih =>
    cases pending with
    | nil => simp
    | cons item rest =>
      rcases item with ⟨depth,child⟩
      cases child with
      | none => contradiction
      | some s =>
        cases depth with
        | zero => contradiction
        | succ depth =>
          change forceState s (fun state => forceNat (tail word) fun next =>
            match WitegPricesRun.action P price c state (digit word) with
            | .failed => false
            | .done => scan P price c fuel rest next
            | .next xs => scan P price c fuel (xs.map (fun x => (depth,x)) ++ rest) next) = true at h
          simp only [forceState_eq,forceNat_eq] at h
          have step := WitegDyadicSingle.act_sound P cover c price up positive s depth (digit word)
          cases ha : WitegPricesRun.action P price c s (digit word) with
          | failed => simp only [ha] at h; contradiction
          | done =>
            rw [ha] at h step
            have restClosed := ih rest _ h
            intro item mem
            rcases List.mem_cons.mp mem with eq | later
            · cases eq
              exact step
            · exact restClosed item later
          | next xs =>
            rw [ha] at h step
            have all := ih _ _ h
            have children : ∀ x ∈ xs, Closed c (depth,x) := by
              intro x hx
              exact all (depth,x) (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
            have current : (visit c (depth+1) s).unresolved = 0 :=
              step (closed_children c depth xs children)
            intro item mem
            rcases List.mem_cons.mp mem with eq | later
            · cases eq
              exact current
            · exact all item (List.mem_append_right _ later)

def run (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode) (cut word fuel : Nat) : Bool :=
  forceConfig (makeConfig w e mode) fun c =>
    forcePacket (WitegDyadicFast.fastTable w e cut) fun p =>
      WitegPriceCache.withTable (valueAt c.tailCap p) 11 (e+2-11) fun price =>
        c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
        scan P price c fuel [(e+2,some ⟨2048,[31,223,607],Fraction.one⟩)] word

theorem sound (P : Nat → Nat → Bool)
    (cover : ∀ w p, WitegDonorFilter.permitted w p = true → P w p = true)
    (w e : Nat) (mode : Mode) (cut word fuel : Nat)
    (h : run P w e mode cut word fuel = true) :
    (searchMode w e mode).unresolved = 0 := by
  simp only [run,forceConfig_eq,forcePacket_eq,WitegDyadicFast.table_eq,
    WitegPriceCache.withTable_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨valid,hw,hc,ht⟩,pass⟩ := h
  apply search_closed rfl valid
  apply scan_sound P cover _ _ _ ht _ _ _ pass
    (e+2,some ⟨2048,[31,223,607],Fraction.one⟩) (by simp)
  intro L hL
  rw [value_eq]
  exact WitegTerminalTable.table_bound _ _ _ _ _ hw hL hc ht

def test (mode : Mode) (w cell : Nat) : Bool :=
  let word := cell >>> 7
  run WitegSingleExceptions.filter w 53 mode (2^(cell%128)) word (word.log2+2)

theorem single (mode : Mode) (w cell : Nat) (h : test mode w cell = true) :
    (searchMode w 53 mode).unresolved = 0 :=
  sound _ WitegSingleExceptions.necessary w 53 mode _ _ _ h

#print axioms scan_sound
#print axioms sound
#print axioms single
end E1052H3Ced9.PackedWorklist
