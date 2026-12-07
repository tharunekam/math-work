import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range

namespace Erdos132.TwelveSingleton

/-- The other five anchor hues are 0,1,2,3,2 in the public order. The list of
external edges is stored by increasing larger site, then increasing smaller site. -/
structure Card where
  lastHue : Nat
  signatures : List Nat
  rim : List Nat
  deriving DecidableEq, Inhabited

def hue (c : Card) (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  c.rim.getD (b*(b-1)/2+a) 0

def corners (signature : Nat) : List Nat :=
  [signature/125%5, signature/25%5, signature/5%5, signature%5]

def retained (omit : Nat) : List Nat :=
  (List.range 7).filter fun j => j != omit

/-- Remove one of seven exterior sites, retaining all four anchors. -/
def face (c : Card) (omit : Nat) : Card :=
  let keep := retained omit
  ⟨c.lastHue, keep.map (fun j => c.signatures.getD j 0),
    keep.flatMap (fun j => ((keep.filter (fun i => decide (i<j))).map (fun i => hue c i j)))⟩

/-- The ten individually ordered spokes from the removed site. -/
def profile (c : Card) (omit : Nat) : List Nat :=
  corners (c.signatures.getD omit 0) ++ (retained omit).map (fun j => hue c j omit)

def coreHues (c : Card) : List Nat :=
  [0,1,2,3,2,c.lastHue] ++ c.signatures.flatMap corners ++ c.rim

/-- Every common edge, both systems of ten spokes and the singleton edge. -/
def glued (c : Card) (p q : List Nat) : List Nat := coreHues c ++ p ++ q ++ [5]

def rareCount (c : Card) (p q : List Nat) : Nat :=
  let hues := glued c p q
  (List.range 6).countP (fun d => let n := hues.count d; decide (1≤n ∧ n≤12))

/-- This numeric code only directs a lookup. The checker then verifies the literal
card and all ten profile entries, so injectivity of a coding function is unnecessary. -/
def routeKey (c : Card) : Nat :=
  let marks := c.signatures.foldl (fun k s => k*625+s) c.lastHue
  c.rim.foldl (fun k s => k*5+s) marks

structure Origin where
  card : Nat
  omit : Nat
  marks : List Nat
  deriving DecidableEq

structure Bucket where
  core : Card
  origins : List Origin

def Bucket.profiles (b : Bucket) : List (List Nat) := b.origins.map Origin.marks

def originCheck (inputs : List Card) (b : Bucket) (o : Origin) : Bool :=
  let raw := inputs.getD o.card default
  decide (o.card < inputs.length ∧ o.omit < 7 ∧ face raw o.omit = b.core ∧
    profile raw o.omit = o.marks)

def pairCheck (b : Bucket) : Bool := b.profiles.all fun p => b.profiles.all fun q =>
  decide (p ≠ q → (glued b.core p q).length=66 ∧ (glued b.core p q).count 5=1 ∧ rareCount b.core p q=4)

def Bucket.checked (inputs : List Card) (b : Bucket) : Bool :=
  pairCheck b && (b.origins.all (originCheck inputs b) && decide b.profiles.Nodup)

inductive Tree where
  | leaf (b : Bucket)
  | fork (threshold : Nat) (left right : Tree)

def Tree.lookup : Tree → Nat → Bucket
  | .leaf b, _ => b
  | .fork t l r, k => if k<t then l.lookup k else r.lookup k

def Tree.checked (inputs : List Card) : Tree → Bool
  | .leaf b => Bucket.checked inputs b
  | .fork _ l r => l.checked inputs && r.checked inputs

def faceCheck (tree : Tree) (c : Card) (i : Nat) : Bool :=
  let parent := face c i
  let bucket := tree.lookup (routeKey parent)
  decide (bucket.core = parent ∧ profile c i ∈ bucket.profiles)

def cardCheck (tree : Tree) (c : Card) : Bool :=
  (List.range 7).all (faceCheck tree c) &&
    (decide (c.signatures.length=7 ∧ c.rim.length=21 ∧ (c.lastHue=3 ∨ c.lastHue=4)) &&
    (c.signatures.all (fun s => decide (s<625)) && c.rim.all (fun d => decide (d<5))))

theorem checked_lookup (inputs : List Card) (key : Nat) (tree : Tree) :
    tree.checked inputs = true → Bucket.checked inputs (tree.lookup key) = true := by
  induction tree with
  | leaf b => exact fun h => h
  | fork t l r il ir =>
    intro h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases less : key<t
    · simpa [Tree.lookup,less] using il hl
    · simpa [Tree.lookup,less] using ir hr

theorem face_binding {tree : Tree} {inputs : List Card}
    (forward : inputs.all (cardCheck tree)=true) {c : Card} (member : c∈inputs)
    {i : Nat} (hi : i<7) :
    let bucket := tree.lookup (routeKey (face c i))
    bucket.core = face c i ∧ profile c i ∈ bucket.profiles := by
  have accepted := List.all_eq_true.mp forward c member
  have all := (Bool.and_eq_true_iff.mp accepted).1
  exact of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))

theorem origin_binding {tree : Tree} {inputs : List Card} (back : tree.checked inputs=true)
    (key : Nat) {o : Origin} (stored : o∈(tree.lookup key).origins) :
    let c := inputs.getD o.card default
    o.card<inputs.length ∧ o.omit<7 ∧ face c o.omit=(tree.lookup key).core ∧
      profile c o.omit=o.marks := by
  have accepted := checked_lookup inputs key tree back
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2).1
  exact of_decide_eq_true (List.all_eq_true.mp all o stored)

theorem compatible_data {tree : Tree} {inputs : List Card}
    (forward : inputs.all (cardCheck tree)=true) (back : tree.checked inputs=true)
    {c d : Card} (hc : c∈inputs) (hd : d∈inputs) {i j : Nat} (hi : i<7) (hj : j<7)
    (same : face c i=face d j) (different : profile c i≠profile d j) :
    let pairs := glued (face c i) (profile c i) (profile d j)
    pairs.length=66 ∧ pairs.count 5=1 ∧ rareCount (face c i) (profile c i) (profile d j)=4 := by
  obtain ⟨core,p⟩ := face_binding forward hc hi
  obtain ⟨_,q⟩ := face_binding forward hd hj
  rw [←same] at q
  have audited := checked_lookup inputs (routeKey (face c i)) tree back
  have pairs := (Bool.and_eq_true_iff.mp audited).1
  have row := List.all_eq_true.mp pairs (profile c i) p
  have cell := List.all_eq_true.mp row (profile d j) q
  have four := (of_decide_eq_true cell) different
  rw [core] at four
  exact four

structure Stats where
  bases : Nat
  pointed : Nat
  withRepetition : Nat
  different : Nat
  deriving DecidableEq

def Stats.plus (a b : Stats) : Stats :=
  ⟨a.bases+b.bases,a.pointed+b.pointed,a.withRepetition+b.withRepetition,a.different+b.different⟩

def Tree.stats : Tree → Stats
  | .leaf b =>
    let k := b.origins.length
    ⟨1,k,k*(k+1)/2,k*(k-1)/2⟩
  | .fork _ l r => l.stats.plus r.stats

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.compatible_data
#print axioms Erdos132.TwelveSingleton.origin_binding
