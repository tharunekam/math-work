prelude
import FleetHelpers.MarkedAncestor
import Init.Data.Nat.Bitwise.Lemmas

namespace FleetHelpers.MarkedCoreEnvelope

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedAncestor

def fastChoices : List Nat → Nat → List Nat
  | [], 0 => [0]
  | [], _+1 => []
  | x :: xs, k =>
    if xs.length+1 < k then [] else
      fastChoices xs k ++
        match k with
        | 0 => []
        | j+1 => (fastChoices xs j).map (fun g => x ||| g)

theorem countSelectedLeLength (p : Nat → Bool) (xs : List Nat) : pickCount p xs ≤ xs.length := by
  induction xs with
  | nil => simp [pickCount]
  | cons x xs ih =>
    cases h : p x <;> simp [pickCount, h] <;> omega

theorem fastContains (p : Nat → Bool) (xs : List Nat) :
    pickMask p xs ∈ fastChoices xs (pickCount p xs) := by
  induction xs with
  | nil => simp [pickMask, pickCount, fastChoices]
  | cons x xs ih =>
    have lim := countSelectedLeLength p xs
    cases h : p x with
    | false =>
      have nk : ¬ xs.length+1 < pickCount p xs := by omega
      simp only [pickMask, pickCount, h, Bool.false_eq_true, if_false, Nat.zero_add, fastChoices, nk]
      exact List.mem_append.mpr (Or.inl ih)
    | true =>
      have nk : ¬ xs.length+1 < (pickCount p xs).succ := by omega
      simp only [pickMask, pickCount, h, if_true, Nat.one_add, fastChoices, nk, if_false]
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

def sizesAt (maximum threshold : Nat) : List Nat :=
  (List.range (maximum+1)).filter (fun n => decide (threshold ≤ n))

def passes (m e g k : Nat) : Bool :=
  (((m == 3 && e == 10) || (m == 4 && e == 12)) && recognized g k)

def testSize (geo : Geometry) (m e g : Nat) (small : Bool) : Bool :=
  every (fun k => !tetraFree geo k || (!small && passes m e g k))
    (fastChoices (hitAtoms geo g) e)

def checkEnvelope (geo : Geometry) (pairs maximum offset m : Nat) (small : Bool) : Bool :=
  every (fun g => every (fun e => testSize geo m e g small) (sizesAt maximum (offset+2*m)))
    (fastChoices (powers pairs) m)

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem sevenEnvelopes : every (fun m => checkEnvelope five 10 7 2 m true) [0,1,2] = true := by decide +kernel
theorem eight0 : checkEnvelope six 15 14 4 0 false = true := by decide +kernel
theorem eight1 : checkEnvelope six 15 14 4 1 false = true := by decide +kernel
theorem eight2 : checkEnvelope six 15 14 4 2 false = true := by decide +kernel
theorem eight3 : checkEnvelope six 15 14 4 3 false = true := by decide +kernel
theorem eight4 : checkEnvelope six 15 14 4 4 false = true := by decide +kernel
private theorem allFrom {α : Type} (xs : List α) (f : α → Bool) (pass : ∀ x∈xs,f x=true) :
    every f xs=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := pass x (by simp)
    have tl := ih (fun y hy => pass y (List.mem_cons_of_mem x hy))
    simp [every,hd,tl]

private theorem memberLength {xs : List Nat} {e k : Nat} (member : k∈fastChoices xs e) : e≤xs.length := by
  cases xs with
  | nil => cases e <;> simp [fastChoices] at *
  | cons a xs =>
    apply Classical.byContradiction
    intro h
    have miss : xs.length+1<e := by simp at h; omega
    simp [fastChoices,miss] at member

private theorem keepTail (x : Nat) {xs : List Nat} {e k : Nat} (p : k∈fastChoices xs e) :
    k∈fastChoices (x::xs) e := by
  have allow : ¬xs.length+1<e := by have l := memberLength p; omega
  simp only [fastChoices,if_neg allow]
  exact List.mem_append.mpr (Or.inl p)

private theorem keepHead (x : Nat) {xs : List Nat} {e k : Nat} (p : k∈fastChoices xs e) :
    x|||k∈fastChoices (x::xs) (e+1) := by
  have allow : ¬xs.length+1<e+1 := by have l := memberLength p; omega
  simp only [fastChoices,if_neg allow]
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,p,rfl⟩))

private theorem filterRestore (xs : List (Nat×Nat)) (f : Nat×Nat → Bool) (e k : Nat)
    (h : k∈fastChoices ((xs.filter f).map Prod.fst) e) : k∈fastChoices (xs.map Prod.fst) e := by
  induction xs generalizing e k with
  | nil => exact h
  | cons x xs ih =>
    cases b : f x with
    | false =>
      have tail : k∈fastChoices ((xs.filter f).map Prod.fst) e := by simpa [b] using h
      exact keepTail x.1 (ih _ _ tail)
    | true =>
      have small : ¬((xs.filter f).map Prod.fst).length+1<e := by
        have u := memberLength h
        simpa [b] using Nat.not_lt_of_ge u
      have source : k∈fastChoices (x.1::((xs.filter f).map Prod.fst)) e := by simpa [b] using h
      simp only [fastChoices,if_neg small] at source
      rcases List.mem_append.mp source with no|yes
      · exact keepTail x.1 (ih _ _ no)
      · cases e with
        | zero => cases yes
        | succ n =>
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp yes
          exact keepHead x.1 (ih _ _ hy)

def combined : List Nat → Nat
  | [] => 0
  | x::xs => x ||| combined xs

private theorem bitPush (x k z : Nat) (h : k &&& z=k) :
    k &&& (x|||z)=k ∧ (x|||k) &&& (x|||z)=x|||k := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have eq := congrArg (fun w : Nat => w.testBit i) h <;>
    simp only [Nat.testBit_and,Nat.testBit_or] at eq ⊢ <;>
    cases a:x.testBit i <;> cases b:k.testBit i <;> cases c:z.testBit i <;> simp_all

private theorem contained (xs : List Nat) (e k : Nat) (inside : k∈fastChoices xs e) :
    k &&& combined xs=k := by
  induction xs generalizing e k with
  | nil =>
    cases e with
    | zero => have h : k=0 := by simpa [fastChoices] using inside
              simp [h,combined]
    | succ e => cases inside
  | cons x xs ih =>
    have valid : ¬xs.length+1<e := by have v := memberLength inside; simp at v; omega
    simp only [fastChoices,if_neg valid] at inside
    rcases List.mem_append.mp inside with no|yes
    · exact (bitPush x k _ (ih _ _ no)).1
    · cases e with
      | zero => cases yes
      | succ e =>
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp yes
        exact (bitPush x w _ (ih _ _ hw)).2

def cyclicFourteen : List Nat := [261091,391125,454585,490397,505771,511943,517613,518875,521015,647030,704250,752254,761326,767847,768827,773867,776919,818684,876254,882493,883543,898430,904669,906727,933694,945885,948923,962027,964029,969982]

theorem cyclicComplete : every (fun k => !tetraFree six k || cyclicFourteen.contains k)
    (fastChoices (powers 20) 14)=true := by decide +kernel

def missesCyclic (g : Nat) : Bool :=
  let pool := combined (hitAtoms six g)
  every (fun k => (k &&& pool)!=k) cyclicFourteen

theorem fivePairsMiss : every missesCyclic (fastChoices (powers 15) 5)=true := by decide +kernel

theorem cyclicNeedsSix {g k : Nat} (grows : g∈fastChoices (powers 15) 5)
    (core : k∈fastChoices (hitAtoms six g) 14) (safe : tetraFree six k=true) : False := by
  have all : k∈fastChoices (powers 20) 14 := filterRestore six.tripleData _ _ _ core
  have inList : k∈cyclicFourteen := by simpa [safe] using everyMem cyclicComplete all
  have cut : ((k &&& combined (hitAtoms six g))!=k)=true := everyMem (everyMem fivePairsMiss grows) inList
  have yes := contained _ _ _ core
  simp [yes] at cut

theorem eight5 : checkEnvelope six 15 14 4 5 false=true := by
  apply allFrom
  intro g hg
  apply allFrom
  intro e he
  have singleton : sizesAt 14 (4+2*5)=[14] := by decide
  have fixed : e=14 := by simpa only [singleton,List.mem_singleton] using he
  subst e
  apply allFrom
  intro k hk
  cases h : tetraFree six k with
  | false => simp [h]
  | true => exact (cyclicNeedsSix hg hk h).elim

theorem sizesMember {n ceiling lower : Nat} (upper : n≤ceiling) (lo : lower≤n) :
    n ∈ sizesAt ceiling lower := by simp [sizesAt]; omega

theorem sevenLinkCap {g k e m : Nat} (edges : e ≤ 7) (omissions : m ≤ 10)
    (selected : g ∈ fastChoices (powers 10) m)
    (core : k ∈ fastChoices (hitAtoms five g) e) (safe : tetraFree five k = true) :
    e+2*(10-m) ≤ 21 := by
  by_cases cap : e+2*(10-m)≤21
  · exact cap
  exfalso
  have casesOf : m=0 ∨ m=1 ∨ m=2 := by omega
  have mm : m ∈ [0,1,2] := by simpa using casesOf
  have cg := everyMem (everyMem sevenEnvelopes mm) selected
  have ck := everyMem cg (sizesMember edges (by omega : 2+2*m≤e))
  have no := everyMem ck core
  simp [safe] at no

theorem eightThreshold {g k e m : Nat} (edges : e ≤ 14) (omissions : m ≤ 15)
    (selected : g ∈ fastChoices (powers 15) m)
    (core : k ∈ fastChoices (hitAtoms six g) e) (safe : tetraFree six k = true)
    (high : 34≤e+2*(15-m)) :
    ((e=10 ∧ m=3) ∨ (e=12 ∧ m=4)) ∧ recognized g k = true := by
  have casesOf : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  have allCases : checkEnvelope six 15 14 4 m false = true := by
    rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eight0
    · exact eight1
    · exact eight2
    · exact eight3
    · exact eight4
    · exact eight5
  have cg := everyMem allCases selected
  have ck := everyMem cg (sizesMember edges (by omega : 4+2*m≤e))
  have yes := everyMem ck core
  have shape : ((m=3 ∧ e=10) ∨ (m=4 ∧ e=12)) ∧ recognized g k = true := by
    simpa [passes, safe] using yes
  rcases shape with ⟨choose, known⟩
  exact ⟨by rcases choose with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide, known⟩

theorem directEqualSize {e ml mr : Nat} (el : ml≤15) (er : mr≤15)
    (tl : 34≤e+2*(15-ml) → (e=10 ∧ ml=3) ∨ (e=12 ∧ ml=4))
    (tr : 34≤e+2*(15-mr) → (e=10 ∧ mr=3) ∨ (e=12 ∧ mr=4))
    (large : 34≤e+(15-ml)+(15-mr)) : ml=mr ∧ ((e=10∧ml=3) ∨ (e=12∧ml=4)) := by
  by_cases h : ml≤mr
  · have a := tl (by omega)
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · have a := tr (by omega)
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem projected (chosen : Nat → Bool) (g : Nat)
    (safe : ∀ row ∈ six.tripleData, chosen row.1 = true → (row.2 &&& g) != 0) :
    pickMask chosen (six.tripleData.map Prod.fst) ∈
      fastChoices (hitAtoms six g) (pickCount chosen (six.tripleData.map Prod.fst)) := by
  have eq := allowedProjection chosen (fun row => (row.2 &&& g) != 0) six.tripleData safe
  rw [eq.1, eq.2]
  exact fastContains _ _

theorem directEightRoot (left right ordinary : Nat → Bool)
    (edgeCap : pickCount ordinary (six.tripleData.map Prod.fst) ≤ 14)
    (high : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      (15-pickCount left (powers 15)) + (15-pickCount right (powers 15)))
    (ll : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 15)) != 0)
    (lr : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 15)) != 0)
    (safe : tetraFree six (pickMask ordinary (six.tripleData.map Prod.fst))=true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled (pickMask left (powers 15))
        (pickMask right (powers 15)) (pickMask ordinary (six.tripleData.map Prod.fst)))
        target rho = true := by
  have ml : pickCount left (powers 15) ≤ 15 := countSelectedLeLength left (powers 15)
  have mr : pickCount right (powers 15) ≤ 15 := countSelectedLeLength right (powers 15)
  have bl := eightThreshold edgeCap ml (fastContains left (powers 15))
    (projected ordinary _ ll) safe
  have br := eightThreshold edgeCap mr (fastContains right (powers 15))
    (projected ordinary _ lr) safe
  have eq := directEqualSize ml mr (fun e => (bl e).1) (fun e => (br e).1) high
  have leftLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount left (powers 15)) := by omega
  have rightLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount right (powers 15)) := by omega
  exact matchingParent (bl leftLarge).2 (br rightLarge).2

#print axioms directEightRoot
#print axioms fastContains
#print axioms sevenLinkCap
#print axioms eightThreshold
#print axioms directEqualSize
end FleetHelpers.MarkedCoreEnvelope
