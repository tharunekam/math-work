import GeometryTransfer

/-! Executable bit-mask refinement of exact open-column group selection and transitions. -/
namespace CapDP.BitTransfer
open CapDP.GeometryTransfer
abbrev CG := CapDP.GeometryTransfer.Group

def encode (s : Rows) : Nat := Finset.fold (· ||| ·) 0 (fun r => 2^r) s

theorem bit_encode (s : Rows) (r : Nat) : (encode s).testBit r = true ↔ r ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [encode]
  | @insert a s ha ih =>
    have fold : encode (insert a s) = (2^a ||| encode s) := Finset.fold_insert ha
    rw [fold]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Finset.mem_insert, ih]
    exact or_congr eq_comm Iff.rfl

private theorem bool_eq_of_true {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem encode_injective : Function.Injective encode := by
  intro a b eq
  ext r
  rw [← bit_encode,← bit_encode,eq]

theorem encode_or (a b : Rows) : encode (a ∪ b) = (encode a ||| encode b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode, Nat.testBit_or, Bool.or_eq_true, bit_encode, bit_encode, Finset.mem_union]

theorem encode_and (a b : Rows) : encode (a ∩ b) = (encode a &&& encode b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode, Nat.testBit_and, Bool.and_eq_true, bit_encode, bit_encode, Finset.mem_inter]

theorem encode_range (h : Nat) : encode (Finset.range h) = 2^h-1 := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Finset.mem_range]

theorem encode_empty : encode ∅ = 0 := by simp [encode]

theorem disjoint_iff_zero (a b : Rows) : Disjoint a b ↔ (encode a &&& encode b) = 0 := by
  rw [←encode_and,←encode_empty,encode_injective.eq_iff]
  exact Finset.disjoint_iff_inter_eq_empty

structure Bits where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def pack (g : CG) : Bits := ⟨encode g.first,encode g.middle,encode g.last⟩
def add (a b : Bits) : Bits := ⟨a.x ||| b.x,a.y ||| b.y,a.z ||| b.z⟩
def Clear (a b : Bits) : Prop := (a.x &&& b.x)=0 ∧ (a.y &&& b.y)=0 ∧ (a.z &&& b.z)=0
instance (a b : Bits) : Decidable (Clear a b) := by unfold Clear; infer_instance

theorem pack_combine (a b : CG) : pack (combine a b) = add (pack a) (pack b) := by
  simp only [pack, combine, add, encode_or]

theorem pack_clear (a b : CG) : Clear (pack a) (pack b) ↔ Compatible a b := by
  simp only [Clear,pack,Compatible,←disjoint_iff_zero]

/-- Linear append/filter at each of the 4h placement stages. Coincident
physical footprints may be present more than once in the returned list. -/
def enumerate : List CG → List Bits
  | [] => [pack emptyGroup]
  | t :: ts =>
    let prior := enumerate ts
    prior ++ (prior.filter (fun g => decide (Clear (pack t) g))).map (add (pack t))

theorem enumerate_spec (pool : List CG) (v : Bits) :
    v ∈ enumerate pool ↔ ∃ g ∈ groups pool, pack g = v := by
  induction pool generalizing v with
  | nil => simp [enumerate,groups,eq_comm]
  | cons t ts ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with keep | ins
      · obtain ⟨g,hg,eq⟩ := (ih _).mp keep
        exact ⟨g,Finset.mem_union_left _ hg,eq⟩
      · obtain ⟨p,hp,eq⟩ := List.mem_map.mp ins
        obtain ⟨prior,clear⟩ := List.mem_filter.mp hp
        obtain ⟨g,hg,rfl⟩ := (ih _).mp prior
        refine ⟨combine t g,Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨g,Finset.mem_filter.mpr ⟨hg,(pack_clear t g).mp (of_decide_eq_true clear)⟩,rfl⟩),?_⟩
        exact (pack_combine t g).trans eq
    · rintro ⟨g,hg,rfl⟩
      rw [groups] at hg
      rcases Finset.mem_union.mp hg with keep | ins
      · exact List.mem_append.mpr (Or.inl ((ih _).mpr ⟨g,keep,rfl⟩))
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ins
        obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ha
        apply List.mem_append.mpr
        apply Or.inr
        exact List.mem_map.mpr ⟨pack a,List.mem_filter.mpr
          ⟨(ih _).mpr ⟨a,hm,rfl⟩,decide_eq_true ((pack_clear t a).mpr hc)⟩,(pack_combine t a).symm⟩

/-- Persistent binary radix index. Insert and lookup visit exactly the
number of bits in a key, independent of the number of occupied groups. -/
inductive Trie where
  | nil
  | node (items : List Bits) (zero one : Trie)

def entries : Trie → List Bits | .nil => [] | .node a _ _ => a
def zeroChild : Trie → Trie | .nil => .nil | .node _ a _ => a
def oneChild : Trie → Trie | .nil => .nil | .node _ _ a => a

def put : List Bool → Bits → Trie → Trie
  | [], g, t => .node (g::entries t) (zeroChild t) (oneChild t)
  | false::ks, g, t => .node (entries t) (put ks g (zeroChild t)) (oneChild t)
  | true::ks, g, t => .node (entries t) (zeroChild t) (put ks g (oneChild t))

def get : List Bool → Trie → List Bits
  | [], t => entries t
  | false::ks, t => get ks (zeroChild t)
  | true::ks, t => get ks (oneChild t)

theorem get_nil (k : List Bool) : get k .nil = [] := by
  induction k with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem get_put (key wanted : List Bool) (g : Bits) (t : Trie) :
    get wanted (put key g t) = if key=wanted then g::get wanted t else get wanted t := by
  induction key generalizing wanted t with
  | nil =>
    cases wanted with
    | nil => rfl
    | cons b bs => cases b <;> simp [put,get,zeroChild,oneChild]
  | cons bit rest ih =>
    cases wanted with
    | nil => cases bit <;> simp [put,get,entries]
    | cons b bs =>
      cases bit <;> cases b <;> simp [put,get,zeroChild,oneChild,ih]

def rowKey (height mask : Nat) : List Bool := (List.range height).map mask.testBit

def need (height target now : Nat) : List Bool :=
  (List.range height).map fun i => target.testBit i && !now.testBit i

def indexFrom (height : Nat) (pool : List Bits) (start : Trie) : Trie :=
  pool.foldl (fun t g => put (rowKey height g.x) g t) start

theorem indexFrom_spec (height : Nat) (pool : List Bits) (t : Trie) (wanted : List Bool) (g : Bits) :
    g ∈ get wanted (indexFrom height pool t) ↔
      g ∈ get wanted t ∨ g ∈ pool ∧ rowKey height g.x = wanted := by
  induction pool generalizing t with
  | nil => simp [indexFrom]
  | cons p ps ih =>
    change (g ∈ get wanted (indexFrom height ps (put (rowKey height p.x) p t))) ↔ _
    rw [ih,get_put]
    by_cases eq : rowKey height p.x = wanted
    · rw [if_pos eq]
      simp only [List.mem_cons]
      aesop
    · rw [if_neg eq]
      simp only [List.mem_cons]
      aesop

structure Carry where
  x : Nat
  y : Nat
  deriving DecidableEq

def packState (s : Boundary) : Carry := ⟨encode s.now,encode s.next⟩
def takeStep (s : Carry) (g : Bits) : Carry := ⟨s.y ||| g.y,g.z⟩

def Okay (h target : Nat) (s : Carry) (g : Bits) : Prop :=
  (s.x &&& g.x)=0 ∧ (s.y &&& g.y)=0 ∧ ((s.x ||| g.x) &&& (2^h-1))=target
instance (h target : Nat) (s : Carry) (g : Bits) : Decidable (Okay h target s g) := by
  unfold Okay
  infer_instance

theorem takeStep_refines (s : Boundary) (g : CG) :
    takeStep (packState s) (pack g) = packState (advance s g) := by
  simp only [takeStep,packState,pack,advance,encode_or]

theorem okay_iff_fits (h : Nat) (target : Rows) (s : Boundary) (g : CG) :
    Okay h (encode target) (packState s) (pack g) ↔ Fits (Finset.range h) target s g := by
  simp only [Okay,packState,pack,Fits]
  rw [←disjoint_iff_zero s.now g.first,←disjoint_iff_zero s.next g.middle,
    ←encode_range h,←encode_or s.now g.first,←encode_and (s.now ∪ g.first) (Finset.range h),
    encode_injective.eq_iff]

theorem fit_key (h : Nat) (target : Rows) (s : Boundary) (g : CG)
    (fit : Fits (Finset.range h) target s g) :
    rowKey h (pack g).x = need h (encode target) (packState s).x := by
  apply List.map_congr_left
  intro r hr
  have inside : r ∈ Finset.range h := Finset.mem_range.mpr (List.mem_range.mp hr)
  have covered : r ∈ target ↔ r ∈ s.now ∨ r ∈ g.first := by
    rw [←fit.2.2,Finset.mem_inter,Finset.mem_union]
    exact and_iff_left inside
  have old := bit_encode s.now r
  have first := bit_encode g.first r
  have required := bit_encode target r
  have disj : r ∈ s.now → r ∈ g.first → False := fun a b => Finset.disjoint_left.mp fit.1 a b
  change (encode g.first).testBit r = ((encode target).testBit r && !(encode s.now).testBit r)
  cases e₁ : (encode g.first).testBit r <;> cases e₂ : (encode target).testBit r <;>
    cases e₃ : (encode s.now).testBit r <;> simp_all

def matching (h target : Nat) (s : Carry) (index : Trie) : List Bits :=
  (get (need h target s.x) index).filter fun g => decide (Okay h target s g)

theorem matching_spec (h : Nat) (pool : List CG) (target : Rows) (s : Boundary) (v : Bits) :
    v ∈ matching h (encode target) (packState s) (indexFrom h (enumerate pool) .nil) ↔
      ∃ g ∈ groups pool, Fits (Finset.range h) target s g ∧ pack g = v := by
  constructor
  · intro hv
    obtain ⟨hm,ok⟩ := List.mem_filter.mp hv
    rw [indexFrom_spec,get_nil] at hm
    rcases hm with emp | ⟨en,_⟩
    · simp at emp
    · obtain ⟨g,hg,rfl⟩ := (enumerate_spec ..).mp en
      exact ⟨g,hg,(okay_iff_fits ..).mp (of_decide_eq_true ok),rfl⟩
  · rintro ⟨g,hg,fit,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨(indexFrom_spec ..).mpr (Or.inr ⟨(enumerate_spec ..).mpr ⟨g,hg,rfl⟩,
      fit_key h target s g fit⟩),decide_eq_true ((okay_iff_fits ..).mpr fit)⟩

theorem encode_sdiff (a b : Rows) : encode (a \ b) = (encode a ^^^ (encode a &&& encode b)) := by
  apply Nat.eq_of_testBit_eq
  intro r
  have diff := bit_encode (a \ b) r
  have x := bit_encode a r
  have y := bit_encode b r
  rw [Finset.mem_sdiff] at diff
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases h₁ : (encode a).testBit r <;> cases h₂ : (encode b).testBit r <;>
    cases h₃ : (encode (a \ b)).testBit r <;> simp_all

def overhang (h : Nat) (s : Carry) (g : Bits) : Nat :=
  let total := s.x ||| g.x
  total ^^^ (total &&& (2^h-1))

theorem overhang_refines (h : Nat) (s : Boundary) (g : CG) :
    overhang h (packState s) (pack g) = encode (emitted (Finset.range h) s g) := by
  simp only [overhang,packState,pack,emitted,encode_sdiff,encode_range,encode_or]

def transitions (h target : Nat) (s : Carry) (index : Trie) : List (Carry × Nat) :=
  (matching h target s index).map (fun g => (takeStep s g,overhang h s g))

theorem transitions_spec (h : Nat) (pool : List CG) (target : Rows) (s : Boundary) (p : Carry × Nat) :
    p ∈ transitions h (encode target) (packState s) (indexFrom h (enumerate pool) .nil) ↔
      ∃ g ∈ groups pool, Fits (Finset.range h) target s g ∧
        (packState (advance s g),encode (emitted (Finset.range h) s g)) = p := by
  constructor
  · intro hp
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hp
    obtain ⟨g,hg,fit,rfl⟩ := (matching_spec ..).mp hv
    exact ⟨g,hg,fit,by simpa only [takeStep_refines,overhang_refines] using eq⟩
  · rintro ⟨g,hg,fit,rfl⟩
    exact List.mem_map.mpr ⟨pack g,(matching_spec ..).mpr ⟨g,hg,fit,rfl⟩,
      by simp only [takeStep_refines,overhang_refines]⟩

theorem three_row_group_control : (enumerate (tilesAt 3)).length = 19 := by decide

theorem three_row_transition_control :
    (transitions 3 7 ⟨0,0⟩ (indexFrom 3 (enumerate (tilesAt 3)) .nil)).length = 5 := by decide

end CapDP.BitTransfer
