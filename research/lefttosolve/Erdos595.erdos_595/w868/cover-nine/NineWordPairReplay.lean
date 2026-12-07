import Mathlib
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

-- Source: CoverSearchSound.lean

namespace W868.CoverSearch

universe u v

/-- The indicated pool contains a colouring that survives every allowed
list of attachments within the edge budget. -/
def SafePool {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget : Nat) : Prop :=
  ∀ xs : List A, (xs.map cost).sum ≤ budget → ∃ c, pool c ∧ ∀ s ∈ xs, ¬blocks s c

/-- A node chooses a proper colouring still compatible with all previously
accounted-for attachments. Every attachment that blocks this colouring
leads to a cheaper remaining instance. A dominating replacement may
remove additional colourings while charging a smaller cost. -/
theorem pivot {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (replace : A → A)
    (price : ∀ s, blocks s c → cost s ≤ budget → cost (replace s) ≤ cost s)
    (stronger : ∀ s, blocks s c → cost s ≤ budget → ∀ t, blocks s t → blocks (replace s) t)
    (branches : ∀ s, blocks s c → cost s ≤ budget →
      SafePool cost blocks (fun t => pool t ∧ ¬blocks (replace s) t) (budget-cost (replace s))) :
    SafePool cost blocks pool budget := by
  intro xs fits
  by_cases clean : ∀ s ∈ xs, ¬blocks s c
  · exact ⟨c,member,clean⟩
  · obtain ⟨s,proof⟩ := Classical.not_forall.mp clean
    have inside : s ∈ xs := Classical.byContradiction (fun no => proof (fun h => False.elim (no h)))
    have hit : blocks s c := Classical.byContradiction (fun no => proof (fun _ => no))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits
    have affordable : cost s ≤ budget := by omega
    have cheaper := price s hit affordable
    have left : ((pre++post).map cost).sum ≤ budget - cost (replace s) := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool,miss⟩,other⟩ := branches s hit affordable (pre++post) left
    refine ⟨d,inPool,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with before | tail
    · exact other t (List.mem_append_left _ before)
    · rcases List.mem_cons.mp tail with eq | after
      · exact fun h => miss (stronger s hit affordable d (by simpa only [eq] using h))
      · exact other t (List.mem_append_right _ after)

/-- If every attachment that blocks the chosen colouring already exceeds
the residual edge budget, the node closes immediately. -/
theorem terminal {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (expensive : ∀ s, blocks s c → budget < cost s) : SafePool cost blocks pool budget := by
  apply pivot c member id
  · exact fun _ _ _ => Nat.le_refl _
  · exact fun _ _ _ _ h => h
  · intro s hit low
    exact False.elim ((Nat.not_lt_of_ge low) (expensive s hit))

end W868.CoverSearch


-- Source: CountedCoverSearch.lean

namespace W868.CoverSearch

universe u v

/-- The attachment count is fixed, and only attachments costing at least
four are retained. The pool describes the proper colourings still available. -/
def CountSafe {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget m : Nat) : Prop :=
  ∀ xs : List A, xs.length = m → (∀ s ∈ xs, 4 ≤ cost s) → (xs.map cost).sum ≤ budget →
    ∃ c, pool c ∧ ∀ s ∈ xs, ¬ blocks s c

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem remove_cheap {A : Type v} {C : Type u} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} (xs : List A)
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s) :
    ∃ ys : List A, (ys.map cost).sum ≤ (xs.map cost).sum ∧ (∀ s ∈ ys, 4 ≤ cost s) ∧
      ∀ c, pool c → (∀ s ∈ ys, ¬blocks s c) → ∀ s ∈ xs, ¬blocks s c := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h),fun _ _ h => h⟩
  | cons s xs ih =>
    obtain ⟨ys,fits,floor,restore⟩ := ih
    by_cases large : 4 ≤ cost s
    · refine ⟨s :: ys,?_,?_,?_⟩
      · exact Nat.add_le_add_left fits (cost s)
      · intro a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact large
        · exact floor a tail
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact clear _ List.mem_cons_self
        · exact restore c hc (fun t ht => clear t (List.mem_cons_of_mem _ ht)) a tail
    · refine ⟨ys,?_,floor,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        omega
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact fun hit => large (price _ c hc hit)
        · exact restore c hc clear a tail

theorem safe_of_counts {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget : Nat}
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s)
    (checked : ∀ m, 4*m ≤ budget → CountSafe cost blocks pool budget m) :
    SafePool cost blocks pool budget := by
  intro xs fits
  obtain ⟨ys,cheaper,floor,restore⟩ := remove_cheap xs price
  have small := Nat.le_trans cheaper fits
  obtain ⟨c,inPool,clear⟩ := checked ys.length (Nat.le_trans (floor_sum ys floor) small) ys rfl floor small
  exact ⟨c,inPool,restore c inPool clear⟩

theorem counted_pivot {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget m : Nat}
    (c : C) (inPool : pool c)
    (checked : ∀ s, blocks s c → 4 ≤ cost s → cost s + 4*m ≤ budget →
      CountSafe cost blocks (fun d => pool d ∧ ¬blocks s d) (budget-cost s) m) :
    CountSafe cost blocks pool budget (m+1) := by
  intro xs size floor fits
  by_cases clear : ∀ s ∈ xs, ¬ blocks s c
  · exact ⟨c,inPool,clear⟩
  · obtain ⟨s,fails⟩ := Classical.not_forall.mp clear
    have member : s ∈ xs := Classical.byContradiction (fun no => fails (fun h => False.elim (no h)))
    have blocked : blocks s c := Classical.byContradiction (fun no => fails (fun _ => no))
    have large := floor s member
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    have kept : ∀ a ∈ pre ++ post, 4 ≤ cost a := by
      intro a alive
      rcases List.mem_append.mp alive with front | back
      · exact floor _ (List.mem_append_left _ front)
      · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ back))
    have length : (pre ++ post).length = m := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have rest := floor_sum (pre ++ post) kept
    rw [length] at rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits rest
    have available : cost s + 4*m ≤ budget := by omega
    have smaller : ((pre ++ post).map cost).sum ≤ budget - cost s := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool',miss⟩,other⟩ := checked s blocked large available (pre++post) length kept smaller
    refine ⟨d,inPool',?_⟩
    intro a ha
    rcases List.mem_append.mp ha with front | tail
    · exact other _ (List.mem_append_left _ front)
    · rcases List.mem_cons.mp tail with rfl | back
      · exact miss
      · exact other _ (List.mem_append_right _ back)

end W868.CoverSearch


-- Source: WeightedCoverCore.lean

namespace W868.PositiveCover

universe u v

def mass {C : Type u} : List (C × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def charge {C : Type u} {A : Type v} (blocks : A → C → Bool) (s : A) :
    List (C × Nat) → Nat
  | [] => 0
  | (c,w) :: rest => (if blocks s c then w else 0) + charge blocks s rest

def load {C : Type u} {A : Type v} (blocks : A → C → Bool) : List A → List (C × Nat) → Nat
  | [], _ => 0
  | s :: xs, colors => charge blocks s colors + load blocks xs colors

private theorem separate {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (c : C) (w : Nat) (colors : List (C × Nat)) :
    load blocks xs ((c,w)::colors) = load blocks xs [(c,w)] + load blocks xs colors := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [load,charge,ih]
    omega

private theorem hit_once {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {xs : List A} {c : C} (w : Nat) {s : A} (inside : s ∈ xs) (hits : blocks s c = true) :
    w ≤ load blocks xs [(c,w)] := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons a xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · simp only [load,charge,hits,ite_true,Nat.add_zero]
      omega
    · have smaller := ih tail
      simp only [load]
      omega

private theorem hit_every {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (colors : List (C × Nat))
    (hit : ∀ p ∈ colors, ∃ s ∈ xs, blocks s p.1 = true) :
    mass colors ≤ load blocks xs colors := by
  induction colors with
  | nil => exact Nat.zero_le _
  | cons p colors ih =>
    obtain ⟨s,mem,yes⟩ := hit p List.mem_cons_self
    have left := hit_once p.2 mem yes
    have right := ih (fun q hq => hit q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨c,w⟩
    change w ≤ load blocks xs [(c,w)] at left
    rw [separate]
    change w + mass colors ≤ _
    omega

private theorem price_sum {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (cost : A → Nat) (xs : List A) (colors : List (C × Nat)) (scale offset : Int)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset) :
    (load blocks xs colors : Int) ≤ scale * ((xs.map cost).sum : Int) + offset * (xs.length : Int) := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have head := price a List.mem_cons_self
    have tail := ih (fun s hs => price s (List.mem_cons_of_mem _ hs))
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

/-- The certificate gives nonnegative integer weights as natural numbers.
A signed offset charges each attachment, and the total charge is bounded
using the exact attachment count. -/
theorem weighted_list {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {cost : A → Nat} {pool : C → Prop} (xs : List A) (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (budget : Nat)
    (scaleNonneg : 0 ≤ scale) (fits : (xs.map cost).sum ≤ budget)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int)) :
    ∃ c, pool c ∧ ∀ s ∈ xs, blocks s c = false := by
  apply Classical.byContradiction
  intro missing
  have hit (p : C × Nat) (inside : p ∈ colors) : ∃ s ∈ xs, blocks s p.1 = true := by
    apply Classical.byContradiction
    intro nobody
    apply missing
    refine ⟨p.1,valid p inside,?_⟩
    intro s mem
    cases yes : blocks s p.1 with
    | false => rfl
    | true => exact False.elim (nobody ⟨s,mem,yes⟩)
  have lower := hit_every blocks xs colors hit
  have upper := price_sum blocks cost xs colors scale offset price
  have castFits : ((xs.map cost).sum : Int) ≤ (budget : Int) := by omega
  have monotone := Int.mul_le_mul_of_nonneg_left castFits scaleNonneg
  omega

end W868.PositiveCover


-- Source: CountedCoverLeaves.lean

namespace W868.PositiveCover

open W868.CoverSearch

universe u v

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem member_budget {A : Type v} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := floor_sum (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

theorem constant_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (c : C) (valid : pool c)
    (clear : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget → blocks s c = false) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  refine ⟨c,valid,?_⟩
  intro s inside hit
  have empty := clear s (floor s inside) (member_budget xs size floor fits inside)
  exact Bool.false_ne_true (empty.symm.trans hit)

/-- A weight leaf with a signed per-attachment offset. All terms checked by
a concrete certificate are integer expressions and Boolean lookups. -/
theorem weighted_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (prices : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass colors : Int)) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  have exactExcess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int) := by
    rw [size]
    exact excess
  obtain ⟨c,belongs,clear⟩ := weighted_list xs colors valid scale offset budget scaleNonneg fits
    (fun s inside => prices s (floor s inside) (member_budget xs size floor fits inside)) exactExcess
  exact ⟨c,belongs,fun s inside h => Bool.false_ne_true ((clear s inside).symm.trans h)⟩

end W868.PositiveCover


-- Source: SevenFamilyCert.lean


namespace W868.SevenFamily

abbrev V := Fin 7
abbrev Colour := Fin 4
abbrev Subset := Fin 128

def contains (s : Subset) (v : V) : Prop := s.val.testBit v.val = true

def pairIndex (i j : Nat) : Nat :=
  let b := max i j
  b * (b - 1) / 2 + min i j

def adjacent (E : Nat) (i j : V) : Bool := i != j && E.testBit (pairIndex i j)

def paint (codes : Array Nat) (k v : V) : Colour :=
  ⟨(codes[k.val]?.getD 0 >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def slot (w o : Nat) : V :=
  ⟨((w >>> o) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def missing (w : Nat) (i : V) : Colour :=
  ⟨(w >>> (7 + 2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Proper (E : Nat) (codes : Array Nat) : Prop :=
  ∀ k i j : V, adjacent E i j = true → paint codes k i ≠ paint codes k j

def RowOK (E : Nat) (codes : Array Nat) (s : Subset) (w : Nat) : Prop :=
  if w.testBit 0 then
    contains s (slot w 1) ∧ contains s (slot w 4) ∧ contains s (slot w 7) ∧
    adjacent E (slot w 1) (slot w 4) = true ∧ adjacent E (slot w 1) (slot w 7) = true ∧
    adjacent E (slot w 4) (slot w 7) = true
  else
    ∀ k : V, k ≠ slot w 1 → k ≠ slot w 4 →
      ∀ v : V, contains s v → paint codes k v ≠ missing w k

instance (s : Subset) (v : V) : Decidable (contains s v) := by
  unfold contains
  infer_instance

instance (E : Nat) (c : Array Nat) : Decidable (Proper E c) := by
  unfold Proper
  infer_instance

instance (E : Nat) (c : Array Nat) (s : Subset) (w : Nat) : Decidable (RowOK E c s w) := by
  unfold RowOK
  split <;> infer_instance

def TriangleFreeOn (R : V → V → Prop) (s : Subset) : Prop :=
  ∀ i j k : V, contains s i → contains s j → contains s k → R i j → R i k → R j k → False

def HasFamily (R : V → V → Prop) : Prop :=
  ∃ f : V → V → Colour, (∀ k i j : V, R i j → f k i ≠ f k j) ∧
    ∀ s : Subset, TriangleFreeOn R s → ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, contains s v → f k v ≠ t

theorem checked_family (E : Nat) (codes rows : Array Nat) (proper : Proper E codes)
    (checked : ∀ s : Subset, RowOK E codes s (rows[s.val]?.getD 0)) :
    HasFamily (fun i j => adjacent E i j = true) := by
  refine ⟨paint codes,proper,?_⟩
  intro s free
  let w := rows[s.val]?.getD 0
  have row : RowOK E codes s w := checked s
  unfold RowOK at row
  split at row
  · obtain ⟨x,y,z,xy,xz,yz⟩ := row
    exact False.elim (free _ _ _ x y z xy xz yz)
  · exact ⟨slot w 1,slot w 4,fun k h k' => ⟨missing w k,row k h k'⟩⟩

end W868.SevenFamily


-- Source: SevenCatalogueStep.lean

namespace W868.SevenFamily

abbrev Relation (n : Nat) := Fin n → Fin n → Bool

def bits {n : Nat} (E : Nat) (x y : Fin n) : Bool :=
  x != y && E.testBit (pairIndex x.val y.val)

def extension (n E m : Nat) (x y : Fin (n+1)) : Bool :=
  if x.val = n then
    if y.val = n then false else m.testBit y.val
  else
    if y.val = n then m.testBit x.val else bits E x y

def Represents {n : Nat} (A B : Relation n) : Prop :=
  ∃ p : Fin n → Fin n, (∀ x, ∃ y, p y = x) ∧ ∀ i j, B (p i) (p j) = A i j

theorem rep_trans {n : Nat} {A B C : Relation n} (ab : Represents A B) (bc : Represents B C) :
    Represents A C := by
  obtain ⟨p,ps,ph⟩ := ab
  obtain ⟨q,qs,qh⟩ := bc
  refine ⟨q ∘ p, ?_, fun i j => (qh (p i) (p j)).trans (ph i j)⟩
  intro x
  obtain ⟨y,rfl⟩ := qs x
  obtain ⟨z,rfl⟩ := ps y
  exact ⟨z,rfl⟩

theorem pack_bits {n : Nat} (f : Fin n → Bool) :
    ∃ m : Fin (2^n), ∀ i : Fin n, m.val.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,correct⟩ := ih (fun i => f i.succ)
    let b : Nat := if f 0 then 1 else 0
    have small : b < 2^1 := by cases h : f 0 <;> simp [b,h]
    have val : b.testBit 0 = f 0 := by cases h : f 0 <;> simp [b,h]
    have size : 2^1 * m.val + b < 2^(n+1) := by
      have hm := m.isLt
      rw [Nat.pow_succ]
      omega
    refine ⟨⟨2^1 * m.val + b,size⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change (2^1*m.val+b).testBit 0 = f 0
      rw [Nat.testBit_two_pow_mul_add _ small]
      exact val
    | succ i =>
      change (2^1*m.val+b).testBit (i.val+1) = f i.succ
      rw [Nat.testBit_two_pow_mul_add _ small]
      simpa using correct i

def Covers (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ∃ k : Fin count, Represents (bits (table k)) R

theorem initial : Covers 0 1 (fun _ => 0) := by
  intro R _ _
  exact ⟨0,id,fun x => ⟨x,rfl⟩,fun i => Fin.elim0 i⟩

theorem advance {n c d : Nat} {old : Fin c → Nat} {next : Fin d → Nat}
    (prev : Covers n c old)
    (steps : ∀ k (m : Fin (2^n)), ∃ h : Fin d,
      Represents (bits (next h)) (extension n (old k) m.val)) :
    Covers (n+1) d next := by
  intro R diag sym
  obtain ⟨k,p,onto,ph⟩ := prev (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc)
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  obtain ⟨h,ref⟩ := steps k m
  refine ⟨h,rep_trans ref ?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j => simpa [q,extension,Nat.ne_of_lt j.isLt] using (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (3*i.val)) % 8) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def StepOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (StepOK n old m new p inv) := by
  unfold StepOK
  infer_instance

theorem checked_step {n old m new p inv : Nat} (ok : StepOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.SevenFamily


-- Source: NineMaskSemantics.lean

namespace W868.NineMasks

open W868.CoverSearch W868.PositiveCover

abbrev Vertex := Fin 9
abbrev Mask := Fin 512

def support (s : Mask) : List Vertex := (List.finRange 9).filter (fun v => s.val.testBit v.val)
def cost (s : Mask) : Nat := (support s).length
def paint (c : Nat) (v : Vertex) : Fin 4 := ⟨(c >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def blocks (s : Mask) (c : Nat) : Bool :=
  decide (∀ k : Fin 4, (support s).any (fun v => decide (paint c v = k)) = true)

theorem blocks_iff (s : Mask) (c : Nat) :
    blocks s c = true ↔ ∀ k : Fin 4, ∃ v ∈ support s, paint c v = k := by
  simp only [blocks,decide_eq_true_eq,List.any_eq_true]

def Proper (E c : Nat) : Prop :=
  ∀ i j : Vertex, W868.SevenFamily.bits E i j = true → paint c i ≠ paint c j

instance (E c : Nat) : Decidable (Proper E c) := by unfold Proper; infer_instance

def Legal (E : Nat) (s : Mask) : Prop :=
  ∀ a ∈ support s, ∀ b ∈ support s, ∀ c ∈ support s,
    W868.SevenFamily.bits E a b = true → W868.SevenFamily.bits E a c = true →
      W868.SevenFamily.bits E b c = true → False

def edgeCount (E : Nat) : Nat := ((List.finRange 36).filter (fun i => E.testBit i.val)).length

def Result (E budget : Nat) : Prop :=
  ∀ xs : List Mask, (∀ s ∈ xs, Legal E s) → (xs.map cost).sum ≤ budget →
    ∃ c : Nat, Proper E c ∧ ∀ s ∈ xs, blocks s c = false

private theorem spare_three : ∀ a b c : Fin 4, ∃ k : Fin 4, a ≠ k ∧ b ≠ k ∧ c ≠ k := by decide

private theorem short_list (xs : List Vertex) (small : xs.length < 4) (f : Vertex → Fin 4) :
    ∃ k : Fin 4, ∀ v ∈ xs, f v ≠ k := by
  cases xs with
  | nil => exact ⟨0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a xs =>
    cases xs with
    | nil =>
      obtain ⟨k,h,_,_⟩ := spare_three (f a) (f a) (f a)
      refine ⟨k,?_⟩
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      subst v
      exact h
    | cons b xs =>
      cases xs with
      | nil =>
        obtain ⟨k,ha,hb,_⟩ := spare_three (f a) (f b) (f b)
        refine ⟨k,?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · exact ha
        · exact hb
      | cons c xs =>
        cases xs with
        | nil =>
          obtain ⟨k,ha,hb,hc⟩ := spare_three (f a) (f b) (f c)
          refine ⟨k,?_⟩
          intro v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        | cons d rest =>
          simp only [List.length_cons] at small
          omega

theorem blocking_cost (s : Mask) (c : Nat) (hit : blocks s c = true) : 4 ≤ cost s := by
  apply Classical.byContradiction
  intro small
  obtain ⟨k,avoids⟩ := short_list (support s) (by unfold cost at small; omega) (paint c)
  obtain ⟨v,inside,eq⟩ := (blocks_iff s c).mp hit k
  exact avoids v inside eq

abbrev Triple := Vertex × Vertex × Vertex

def triMask (t : Triple) : Nat := (2^t.1.val ||| 2^t.2.1.val) ||| 2^t.2.2.val

def Triangle (E : Nat) (t : Triple) : Prop :=
  W868.SevenFamily.bits E t.1 t.2.1 = true ∧
  W868.SevenFamily.bits E t.1 t.2.2 = true ∧
  W868.SevenFamily.bits E t.2.1 t.2.2 = true

instance (E : Nat) (t : Triple) : Decidable (Triangle E t) := by unfold Triangle; infer_instance

def fastLegal (triangles : List Triple) (s : Mask) : Bool :=
  triangles.all (fun t => decide (s.val &&& triMask t ≠ triMask t))

abbrev Attachment (triangles : List Triple) := {s : Mask // fastLegal triangles s = true}

theorem support_member (s : Mask) (v : Vertex) : v ∈ support s ↔ s.val.testBit v.val = true := by
  simp [support]

private theorem tri_inside (s : Mask) (t : Triple) (inside : s.val &&& triMask t = triMask t) :
    t.1 ∈ support s ∧ t.2.1 ∈ support s ∧ t.2.2 ∈ support s := by
  have bit (v : Vertex) (yes : (triMask t).testBit v.val = true) : v ∈ support s := by
    apply (support_member s v).mpr
    have h := congrArg (fun n : Nat => n.testBit v.val) inside
    simpa [Nat.testBit_and,yes] using h
  refine ⟨bit _ ?_,bit _ ?_,bit _ ?_⟩ <;>
    simp [triMask,Nat.testBit_or,Nat.testBit_two_pow]

theorem legal_fast {E : Nat} {triangles : List Triple} (valid : ∀ t ∈ triangles, Triangle E t)
    (s : Mask) (legal : Legal E s) : fastLegal triangles s = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply decide_eq_true
  intro subset
  obtain ⟨a,b,c⟩ := tri_inside s t subset
  obtain ⟨ab,ac,bc⟩ := valid t ht
  exact legal _ a _ b _ c ab ac bc

def Pool (E : Nat) (previous : List Mask) (c : Nat) : Prop :=
  Proper E c ∧ ∀ s ∈ previous, blocks s c = false

def Task (E : Nat) (triangles : List Triple) (previous : List Mask) (budget m : Nat) : Prop :=
  CountSafe (fun s : Attachment triangles => cost s.val)
    (fun s c => blocks s.val c = true) (Pool E previous) budget m

theorem zero_count {E : Nat} {triangles : List Triple} {previous : List Mask} {budget : Nat}
    (c : Nat) (valid : Pool E previous c) : Task E triangles previous budget 0 := by
  intro xs size _ _
  have eq : xs = [] := List.length_eq_zero_iff.mp size
  subst xs
  exact ⟨c,valid,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem finish {E budget : Nat} (triangles : List Triple)
    (valid : ∀ t ∈ triangles, Triangle E t)
    (cases : ∀ m, 4*m ≤ budget → Task E triangles [] budget m) : Result E budget := by
  have all := safe_of_counts
    (cost := fun s : Attachment triangles => cost s.val)
    (blocks := fun s c => blocks s.val c = true) (pool := Pool E [])
    (fun s c _ hit => blocking_cost s.val c hit) cases
  intro xs allowed fits
  have lift (ys : List Mask) (okay : ∀ s ∈ ys, Legal E s) :
      ∃ zs : List (Attachment triangles), zs.map (fun a => a.val) = ys := by
    induction ys with
    | nil => exact ⟨[],rfl⟩
    | cons s ys ih =>
      obtain ⟨zs,eq⟩ := ih (fun a ha => okay a (List.mem_cons_of_mem _ ha))
      exact ⟨⟨s,legal_fast valid s (okay s List.mem_cons_self)⟩ :: zs,congrArg (List.cons s) eq⟩
  obtain ⟨zs,eq⟩ := lift xs allowed
  have charge : (zs.map (fun a => cost a.val)).sum = (xs.map cost).sum := by
    rw [←eq,List.map_map]
    rfl
  obtain ⟨c,hc,avoid⟩ := all zs (by rw [charge]; exact fits)
  refine ⟨c,hc.1,?_⟩
  intro s hs
  rw [←eq] at hs
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hs
  cases h : blocks a.val c with
  | false => rfl
  | true => exact False.elim (avoid a mem h)

end W868.NineMasks


-- Source: NineMaskWords.lean

namespace W868.NineMasks.Words


/-- Bit `s` of coordinate `v` records whether `v` belongs to the mask `s`. -/
def coordinates : Array Nat := #[8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730,10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146919204867276,12619113345828326681952023527723149296451167831145782002563351947032248498892750095813528751215909108414147631234339812568238948528890889361349316711608560,13355637471071225126423931515722554897411352724014212858744092333045803858750303603351283347590378511628981150567083381395178964979993470452478654262869760,13407603346151304507647333602124270744930157291580986197148043437687863763597662002711256755796972443613438635551055889478487182262900810351549134401372160,13407807926820848549984871490950625460264621687587329935306297008442977448960781863686381587396241115434734742314166555940848600484775015044616064818216960,13407807929942597098847186273910239236969444018900783322580063136098668673514857287274768220802268387129003177701362428774192761570871467260109520434626560,13407807929942597099574024998205846127439963814395998898511282403621620416268583029620646167694378705270794824322841769944638336182637648515027502377205760,13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632780869088242247907112362425735876444160]

def coordinate (v : Vertex) : Nat := coordinates[v.val]!

theorem coordinate_bit (v : Vertex) (s : Mask) :
    (coordinate v).testBit s.val = s.val.testBit v.val := by
  have table : ∀ v : Vertex, ∀ s : Mask,
      (coordinate v).testBit s.val = s.val.testBit v.val := by decide
  exact table v s

/-- Sixteen is larger than every attachment cardinality, so no fields overlap. -/
def packedCosts : Nat := 19255054270729893008491005534149248252256602926781282732690012290033276866808550227997693622604181043369877307314662111123331664736047184874077759948250443227256975055791411108947596559321109802036954624006373818143946017559684403162578529602068048730946422771823999999239149825717005481632390412975320206440279958629013623038381969796702446623878923952740084796477918444418310443408990755144638227854376788458924235859745937832180260096754594561627738988715237553750525742696058226208231293151672720457407743312923599856247524705366024968272077418776390695019160354360691986468851967610039890687248939048398439391504

def fastCost (s : Mask) : Nat := (packedCosts >>> (4*s.val)) % 16

theorem fastCost_eq (s : Mask) : fastCost s = cost s := by
  have table : ∀ s : Mask, fastCost s = cost s := by decide
  exact table s

def unionWords : List Nat → Nat
  | [] => 0
  | word :: rest => word ||| unionWords rest

theorem unionWords_bit (words : List Nat) (i : Nat) :
    (unionWords words).testBit i = words.any (fun word => word.testBit i) := by
  induction words with
  | nil => exact Nat.zero_testBit i
  | cons word rest ih =>
    simp only [unionWords,Nat.testBit_or,List.any_cons,ih]

def colourWord (c : Nat) (k : Fin 4) : Nat :=
  unionWords (((List.finRange 9).filter (fun v => decide (paint c v = k))).map coordinate)

theorem colourWord_bit (c : Nat) (k : Fin 4) (s : Mask) :
    (colourWord c k).testBit s.val =
      (support s).any (fun v => decide (paint c v = k)) := by
  unfold colourWord
  rw [unionWords_bit,List.any_map,List.any_filter]
  unfold support
  rw [List.any_filter]
  apply List.any_congr rfl
  intro v
  simp only [Function.comp_apply,coordinate_bit]
  exact Bool.and_comm _ _

def blockWord (c : Nat) : Nat :=
  ((colourWord c 0 &&& colourWord c 1) &&& colourWord c 2) &&& colourWord c 3

private theorem four_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have all : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  exact all k

theorem blockWord_bit (c : Nat) (s : Mask) :
    (blockWord c).testBit s.val = blocks s c := by
  apply Bool.eq_iff_iff.mpr
  simp only [blockWord,Nat.testBit_and,colourWord_bit,Bool.and_eq_true_iff,
    blocks,decide_eq_true_eq]
  constructor
  · intro h k
    rcases four_cases k with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

def triangleWord (t : Triple) : Nat :=
  (coordinate t.1 &&& coordinate t.2.1) &&& coordinate t.2.2

theorem triangleWord_bit (t : Triple) (s : Mask) :
    (triangleWord t).testBit s.val =
      ((s.val.testBit t.1.val && s.val.testBit t.2.1.val) && s.val.testBit t.2.2.val) := by
  simp only [triangleWord,Nat.testBit_and,coordinate_bit]

private theorem mask_power (s : Mask) (v : Vertex) (yes : s.val.testBit v.val = true) :
    s.val &&& 2^v.val = 2^v.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases equal : v.val = i
  · rw [← equal]
    simp only [Nat.testBit_and,Nat.testBit_two_pow,decide_true,yes,Bool.and_self]
  · simp only [Nat.testBit_and,Nat.testBit_two_pow,equal,decide_false,Bool.and_false]

private theorem triangle_inside (t : Triple) (s : Mask)
    (hit : (triangleWord t).testBit s.val = true) : s.val &&& triMask t = triMask t := by
  rw [triangleWord_bit] at hit
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  unfold triMask
  rw [Nat.and_or_distrib_left,Nat.and_or_distrib_left,
    mask_power s t.1 a,mask_power s t.2.1 b,mask_power s t.2.2 c]

def legalWord (triangles : List Triple) : Nat :=
  (2^512-1) ^^^ unionWords (triangles.map triangleWord)

theorem legalWord_true {triangles : List Triple} (s : Mask)
    (legal : fastLegal triangles s = true) : (legalWord triangles).testBit s.val = true := by
  have absent : triangles.any (fun t => (triangleWord t).testBit s.val) = false := by
    apply List.any_eq_false.mpr
    intro t inside hit
    have noTriangle := List.all_eq_true.mp legal t inside
    have different : s.val &&& triMask t ≠ triMask t := of_decide_eq_true noTriangle
    exact different (triangle_inside t s hit)
  unfold legalWord
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,unionWords_bit,List.any_map]
  change (decide (s.val < 512) ^^ triangles.any (fun t => (triangleWord t).testBit s.val)) = true
  rw [show decide (s.val < 512) = true from decide_eq_true s.isLt,absent]
  rfl

end W868.NineMasks.Words

#print axioms W868.NineMasks.Words.coordinate_bit
#print axioms W868.NineMasks.Words.fastCost_eq
#print axioms W868.NineMasks.Words.blockWord_bit
#print axioms W868.NineMasks.Words.legalWord_true

-- Source: NineMaskWordLeaves.lean

namespace W868.NineMasks.WordLeaves

open W868.NineMasks.Words W868.PositiveCover

/-- The last component stores the verified blocker truth word of the color. -/
abbrev Entry := Nat × Nat × Nat

def colours (entries : List Entry) : List (Nat × Nat) :=
  entries.map (fun p => (p.1,p.2.1))

def codes (entries : List Entry) : List (Nat × Nat) :=
  entries.map (fun p => (p.2.2,p.2.1))

def wordBlocks (s : Mask) (word : Nat) : Bool := word.testBit s.val

theorem charge_eq (entries : List Entry)
    (valid : ∀ p ∈ entries, blockWord p.1 = p.2.2) (s : Mask) :
    charge blocks s (colours entries) = charge wordBlocks s (codes entries) := by
  induction entries with
  | nil => rfl
  | cons p entries ih =>
    have head : blocks s p.1 = wordBlocks s p.2.2 := by
      rw [←blockWord_bit,valid p List.mem_cons_self]
      rfl
    have tail := ih (fun q h => valid q (List.mem_cons_of_mem _ h))
    change (if blocks s p.1 then p.2.1 else 0) + charge blocks s (colours entries) =
      (if wordBlocks s p.2.2 then p.2.1 else 0) + charge wordBlocks s (codes entries)
    rw [head,tail]

private theorem attachment_charge (triangles : List Triple) (s : Attachment triangles)
    (cs : List (Nat × Nat)) :
    charge (fun a : Attachment triangles => blocks a.val) s cs = charge blocks s.val cs := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨c,w⟩ := p
    simp only [charge,ih]

theorem constant {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (c word gate : Nat) (member : Pool E previous c)
    (code : blockWord c = word) (gateCode : legalWord triangles = gate)
    (rows : ∀ s : Mask, gate.testBit s.val = true → 4 ≤ fastCost s →
      fastCost s + 4*(m-1) ≤ budget → word.testBit s.val = false) :
    Task E triangles previous budget m := by
  apply constant_leaf c member
  intro s floor bound
  have allowed := legalWord_true s.val s.property
  rw [gateCode] at allowed
  have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor
  have high : fastCost s.val + 4*(m-1) ≤ budget := by rw [fastCost_eq]; exact bound
  rw [←blockWord_bit,code]
  exact rows s.val allowed low high

theorem weighted {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (entries : List Entry) (gate : Nat)
    (valid : ∀ p ∈ entries, blockWord p.1 = p.2.2)
    (member : ∀ p ∈ entries, Pool E previous p.1)
    (gateCode : legalWord triangles = gate) (scale offset : Int) (nonneg : 0 ≤ scale)
    (rows : ∀ s : Mask, gate.testBit s.val = true → 4 ≤ fastCost s →
      fastCost s + 4*(m-1) ≤ budget →
      (charge wordBlocks s (codes entries) : Int) ≤ scale * (fastCost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass (colours entries) : Int)) :
    Task E triangles previous budget m := by
  refine weighted_leaf (colours entries) ?_ scale offset nonneg ?_ excess
  · intro p inside
    obtain ⟨q,belongs,rfl⟩ := List.mem_map.mp inside
    exact member q belongs
  · intro s floor bound
    have allowed := legalWord_true s.val s.property
    rw [gateCode] at allowed
    have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor
    have high : fastCost s.val + 4*(m-1) ≤ budget := by rw [fastCost_eq]; exact bound
    have price := rows s.val allowed low high
    rw [fastCost_eq] at price
    rw [attachment_charge,charge_eq entries valid s.val]
    exact price

end W868.NineMasks.WordLeaves

#print axioms W868.NineMasks.WordLeaves.charge_eq
#print axioms W868.NineMasks.WordLeaves.constant
#print axioms W868.NineMasks.WordLeaves.weighted

-- Source: NineWordBatch64to66.lean

namespace W868.NineMasks.WordHeavyPilot
open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,5,6),(0,5,7),(1,2,6),(1,2,7),(1,2,8),(3,4,5),(3,4,8),(3,5,7),(4,5,6)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 8421893636 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gate_code : legalWord triangles = 65559732273347887361263292616682694981440453870410541812965652338781130978509825288481472956331467351732803488599663884710857752281298430446272511 := by decide
private theorem proper194628 : Proper 8421893636 194628 := by decide
private theorem blocker194628 : blockWord 194628 = 13397369829843183165949058994887356145886405854038630367389194469027488387455204437715757076438837128847558620765955328082610202546999518934370558689673216 := by decide
private theorem proper194640 : Proper 8421893636 194640 := by decide
private theorem blocker194640 : blockWord 194640 = 13404725443623080734303110244363511360364280242778542573335682206669147217474256581545124457416756001704236884382732953666368521919260240398441349432475648 := by decide
private theorem proper194820 : Proper 8421893636 194820 := by decide
private theorem blocker194820 : blockWord 194820 = 13406744066132138662169751135963744102693719619168322812748337096462879088046827773486155914333223893281464569651450062216265141278650124163543759518171136 := by decide
private theorem proper194832 : Proper 8421893636 194832 := by decide
private theorem blocker194832 : blockWord 194832 = 13404317868132256582293514933881929275285701383425077684407023831563260665274620784337715812290913098902762712692059269573600915887449344518912079831236608 := by decide
private theorem proper243204 : Proper 8421893636 243204 := by decide
private theorem blocker243204 : blockWord 243204 = 13406784979144346554423901919071369110692093785282024965245706171129651651944312894823982707650832460158291665895077207389591871813448348524800428103172096 := by decide
private theorem proper243216 : Proper 8421893636 243216 := by decide
private theorem blocker243216 : blockWord 243216 = 13404329899167587668570601544449363029354504105506795693583642295085395633568284071817837449782849035893946794139023019998715806942453783388674381691486208 := by decide
private theorem proper255108 : Proper 8421893636 255108 := by decide
private theorem blocker255108 : blockWord 255108 = 13407803917871359486413140012661394670779186821248347490699127527424347935352576169487276965627757363174439134237453460130064888941514839421031915408326656 := by decide
private theorem proper255120 : Proper 8421893636 255120 := by decide
private theorem blocker255120 : blockWord 255120 = 13407794290839545512617411502959552074095454716041408350869794634472367866422360781631026692472793816581615237991478430210504572198888633915339341192757248 := by decide
private theorem proper259204 : Proper 8421893636 259204 := by decide
private theorem blocker259204 : blockWord 259204 = 13355633474611159644056372971138994992179198112642429310646172576315101933934611578112303280662518272828704274242376651273947542062039726607917751822450688 := by decide
private theorem proper259216 : Proper 8421893636 259216 := by decide
private theorem blocker259216 : blockWord 259216 = 13355623885038613428913546126767308322367035349670759543751986534062765861804014563418872346540323962714437452543181641117123185273156602727556574823317504 := by decide
private theorem proper259236 : Proper 8421893636 259236 := by decide
private theorem blocker259236 : blockWord 259236 = 13404670899808193283362789200787048550002381054899281742652503879949125942628097996231886551385349360279087911093876366316290136089069551792650512383344640 := by decide
private theorem proper259588 : Proper 8421893636 259588 := by decide
private theorem blocker259588 : blockWord 259588 = 13406580410961806243659685920445874025944384053445254290678622060111413176758649944004492832326642975355152739349814961003506854230440086863810084825202688 := by decide
private theorem proper259600 : Proper 8421893636 259600 := by decide
private theorem blocker259600 : blockWord 259600 = 13404125368446023245608479833026129598421911598786601208168381352584031300047122604270550254648270175788073836409763902578638147596106480426785078010445824 := by decide
private theorem proper260388 : Proper 8421893636 260388 := by decide
private theorem blocker260388 : blockWord 260388 = 13390376913113546424057078938332682387440774890320929809194325738016680646277632340904829966673308496709261099901084513810183674338892843438566270073569280 := by decide

private theorem node1 : Task 8421893636 triangles [] 8 0 := by
  apply zero_count 194832
  refine ⟨proper194832,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private def node2Entries : List WordLeaves.Entry := [(259216,1,13355623885038613428913546126767308322367035349670759543751986534062765861804014563418872346540323962714437452543181641117123185273156602727556574823317504),(259588,1,13406580410961806243659685920445874025944384053445254290678622060111413176758649944004492832326642975355152739349814961003506854230440086863810084825202688),(259204,1,13355633474611159644056372971138994992179198112642429310646172576315101933934611578112303280662518272828704274242376651273947542062039726607917751822450688)]

private theorem node2 : Task 8421893636 triangles [] 8 1 := by
  refine WordLeaves.weighted node2Entries 65559732273347887361263292616682694981440453870410541812965652338781130978509825288481472956331467351732803488599663884710857752281298430446272511 ?_ ?_ gate_code 0 2 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      exact blocker259216
    ·
      exact blocker259588
    ·
      exact blocker259204
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      refine ⟨proper259216,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259588,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259204,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

private def node3Entries : List WordLeaves.Entry := [(194832,1,13404317868132256582293514933881929275285701383425077684407023831563260665274620784337715812290913098902762712692059269573600915887449344518912079831236608),(243216,1,13404329899167587668570601544449363029354504105506795693583642295085395633568284071817837449782849035893946794139023019998715806942453783388674381691486208),(259600,1,13404125368446023245608479833026129598421911598786601208168381352584031300047122604270550254648270175788073836409763902578638147596106480426785078010445824),(194640,1,13404725443623080734303110244363511360364280242778542573335682206669147217474256581545124457416756001704236884382732953666368521919260240398441349432475648),(255120,1,13407794290839545512617411502959552074095454716041408350869794634472367866422360781631026692472793816581615237991478430210504572198888633915339341192757248),(194820,1,13406744066132138662169751135963744102693719619168322812748337096462879088046827773486155914333223893281464569651450062216265141278650124163543759518171136),(243204,1,13406784979144346554423901919071369110692093785282024965245706171129651651944312894823982707650832460158291665895077207389591871813448348524800428103172096),(194628,1,13397369829843183165949058994887356145886405854038630367389194469027488387455204437715757076438837128847558620765955328082610202546999518934370558689673216),(255108,1,13407803917871359486413140012661394670779186821248347490699127527424347935352576169487276965627757363174439134237453460130064888941514839421031915408326656),(259204,1,13355633474611159644056372971138994992179198112642429310646172576315101933934611578112303280662518272828704274242376651273947542062039726607917751822450688),(260388,1,13390376913113546424057078938332682387440774890320929809194325738016680646277632340904829966673308496709261099901084513810183674338892843438566270073569280),(259236,1,13404670899808193283362789200787048550002381054899281742652503879949125942628097996231886551385349360279087911093876366316290136089069551792650512383344640)]

private theorem node3 : Task 8421893636 triangles [] 8 2 := by
  refine WordLeaves.weighted node3Entries 65559732273347887361263292616682694981440453870410541812965652338781130978509825288481472956331467351732803488599663884710857752281298430446272511 ?_ ?_ gate_code 0 4 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node3Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact blocker194832
    ·
      exact blocker243216
    ·
      exact blocker259600
    ·
      exact blocker194640
    ·
      exact blocker255120
    ·
      exact blocker194820
    ·
      exact blocker243204
    ·
      exact blocker194628
    ·
      exact blocker255108
    ·
      exact blocker259204
    ·
      exact blocker260388
    ·
      exact blocker259236
  ·
    intro p hp
    simp only [node3Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      refine ⟨proper194832,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper243216,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259600,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper194640,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper255120,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper194820,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper243204,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper194628,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper255108,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259204,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper260388,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259236,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

theorem checked : Result 8421893636 (28-edgeCount 8421893636) := by
  have count : edgeCount 8421893636 = 20 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.WordHeavyPilot

#print axioms W868.NineMasks.WordHeavyPilot.checked

namespace W868.NineMasks.WordSecondPilot
open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,5,6),(0,5,7),(1,4,6),(1,4,8),(2,3,7),(2,3,8),(3,4,5),(3,4,8),(3,5,7),(4,5,6)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 8421893792 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gate_code : legalWord triangles = 265351059092498511495422022349020149115986916966819231635073053976445407161425470775868687750068884924704126251881438484355172548162166882863939583 := by decide
private theorem proper237120 : Proper 8421893792 237120 := by decide
private theorem blocker237120 : blockWord 237120 = 13355228291001645738396407824779280374752551806709541175592864431404160784062672828606457943760275389878367537321368751137218404727798342524133325655769088 := by decide
private theorem proper259220 : Proper 8421893792 259220 := by decide
private theorem blocker259220 : blockWord 259220 = 13355569541786171071456889923994743641360963356133885792255034049072124167112112660596278670335421483923607177427933258407911348913215844867413656029102080 := by decide
private theorem proper259600 : Proper 8421893792 259600 := by decide
private theorem blocker259600 : blockWord 259600 = 13404125368446023245608479833026129598421911598786601208168381352584031300047122604270550254648270175788073836409763902578638147596106480426785078010445824 := by decide
private theorem proper259620 : Proper 8421893792 259620 := by decide
private theorem blocker259620 : blockWord 259620 = 13390405757630012235473861574981122420548128991474490748243418024486158794637367253782073476919394443571682340863793639592013528681917450921000659142574080 := by decide
private theorem proper260164 : Proper 8421893792 260164 := by decide
private theorem blocker260164 : blockWord 260164 = 13397369826723864925924009703819597174103167117567663041644394155367930334114301025360246182630903833180368524852534324442734412124970145488371427424862208 := by decide

private theorem node1 : Task 8421893792 triangles [] 7 0 := by
  apply zero_count 237120
  refine ⟨proper237120,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private def node2Entries : List WordLeaves.Entry := [(237120,1,13355228291001645738396407824779280374752551806709541175592864431404160784062672828606457943760275389878367537321368751137218404727798342524133325655769088),(259600,1,13404125368446023245608479833026129598421911598786601208168381352584031300047122604270550254648270175788073836409763902578638147596106480426785078010445824),(260164,1,13397369826723864925924009703819597174103167117567663041644394155367930334114301025360246182630903833180368524852534324442734412124970145488371427424862208),(259220,1,13355569541786171071456889923994743641360963356133885792255034049072124167112112660596278670335421483923607177427933258407911348913215844867413656029102080),(259620,1,13390405757630012235473861574981122420548128991474490748243418024486158794637367253782073476919394443571682340863793639592013528681917450921000659142574080)]

private theorem node2 : Task 8421893792 triangles [] 7 1 := by
  refine WordLeaves.weighted node2Entries 265351059092498511495422022349020149115986916966819231635073053976445407161425470775868687750068884924704126251881438484355172548162166882863939583 ?_ ?_ gate_code 0 2 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    ·
      exact blocker237120
    ·
      exact blocker259600
    ·
      exact blocker260164
    ·
      exact blocker259220
    ·
      exact blocker259620
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    ·
      refine ⟨proper237120,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259600,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper260164,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259220,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper259620,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

theorem checked : Result 8421893792 (28-edgeCount 8421893792) := by
  have count : edgeCount 8421893792 = 21 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | k+2 => omega

end W868.NineMasks.WordSecondPilot

#print axioms W868.NineMasks.WordSecondPilot.checked
